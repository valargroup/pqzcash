module

public import PQZcash.Hinoki.Common.Verifier

@[expose] public section

/-!
# What the S1 opening checked

The first tree authenticates the row bytes alone. The second authenticates
the reconstructed rows with their salts. The verifier uses the zero suffix
in the final equation and consumes the entire stream.
-/

namespace PQZcash.Hinoki.Common

open Beep PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {O : blake3.Tables} {before last : Exchange}

/-- The first tree has an unsalted multiproof of exactly the requested
number of complete rows. The zeros in the shared row type are placeholders. -/
def FirstVerified (O : blake3.Tables) (p : Policy) (s : Security) (root : Digest)
    (o : Merkle.Opening) : Prop :=
  ∃ indices rows, indices.length = s.queries ∧ rows.length = indices.length ∧
    (∀ row ∈ rows, row.length = 2 ^ p.first.lanesLog) ∧
    o.rows = openedRows indices rows (List.replicate indices.length (Vector.replicate 32 0)) ∧
    (Merkle.verify root s.positions.log2 (((indices.zip rows).mapM' leaf).runTables O)
      o.siblings).runTables O = true

theorem of_firstQueries {p : Policy} {s : Security} {root : Digest} {o : Merkle.Opening}
    (h : (firstQueries p s root).result O before = .ok (o, last)) :
    FirstVerified O p s root o := by
  unfold firstQueries at h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨indices, _, hi, h⟩ := Step.of_result_bind h
  obtain ⟨values, _, hv, h⟩ := Step.of_result_bind h
  obtain ⟨siblings, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨nodes, _, hn, h⟩ := Step.of_result_bind h
  obtain ⟨ok, _, hok, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hn hok
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  · rename_i good
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have hlen := of_positions hi (Nat.zero_le _)
    refine ⟨indices, cut _ s.queries values, hlen, ?_, ?_, rfl, ?_⟩
    · rw [length_cut, hlen]
    · exact length_of_mem_cut (by rw [of_fields hv])
    · rw [hn.1, hok.1]
      simpa using good

structure Opened (O : blake3.Tables) (s : Schedule) (claim : RingSwitch.PackedClaim)
    (extended binding : List F128) (m : Messages) : Prop where
  first : FirstVerified O s.policy s.first claim.root m.folded.opening
  final : ∃ sent, sent.length = s.finalWords ∧
    m.folded.final = sent ++ List.replicate (2 ^ s.policy.finalLog - s.finalWords) 0
  equation : m.folded.opens (· * ·) s.policy claim extended binding = true
  second : (m.opening.verify m.folded.root s.second.positions.log2).runTables O = true

theorem of_exchange {s : Schedule} {claim : RingSwitch.PackedClaim} {extended binding : List F128}
    {m : Messages} (h : (exchange s claim extended binding).result O before = .ok (m, last)) :
    Opened O s claim extended binding m ∧ last.bytes = [] := by
  simp only [exchange] at h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨batch, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨first, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨roots, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨pins, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨values, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨opened, _, hfirst, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨join, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨second, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨sent, _, hsent, h⟩ := Step.of_result_bind h
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i equation
  obtain ⟨_, _, hsecond, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  split at h
  · obtain ⟨_, _, fail, -⟩ := Step.of_result_bind h
    rw [result_refuseFor] at fail
    cases fail
  rename_i empty
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← h.2, ← hget.2, hget.1]
  exact ⟨⟨of_firstQueries hfirst, ⟨sent, of_fields hsent, rfl⟩,
    by rw [← F128.mulFast_eq_mul]; simpa using equation, (of_queries hsecond).1⟩,
    by simpa using empty⟩

/-- The output of an accepted opening uses the binding points sampled from
its own policy header, and the check consumed all the ring switch's bytes. -/
theorem of_opening {params : Parameters} {out : RingSwitch.Output} {result : Output}
    (h : (opening params out).runTables O = .ok result) :
    ∃ extended, extend params.schedule.policy out.packed = .ok extended ∧
      result.binding = (samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
        (policyHeader params.schedule.policy out.packed))).runTables O ∧
      Opened O params.schedule out.packed extended result.binding.points result.messages ∧
      result.exchange.bytes = [] := by
  simp only [opening] at h
  split at h
  · cases h
  rename_i extended he
  simp only [runTables_bind, runTables_pure] at h
  rw [← Step.result] at h
  cases hstep : (exchange params.schedule out.packed extended
      ((samplePoints 2 ((Transcript.new .witnessBinding).absorbAll
        (policyHeader params.schedule.policy out.packed))).runTables O).points).result O
        { start out.rest with
          transcript := (Transcript.new .opening).absorbAll (openingHeader params out) } with
  | error err => rw [hstep] at h; cases h
  | ok pair =>
    obtain ⟨m, last⟩ := pair
    obtain ⟨opened, done_⟩ := of_exchange hstep
    rw [hstep] at h
    cases h
    exact ⟨extended, he, rfl, opened, done_⟩

end PQZcash.Hinoki.Common
