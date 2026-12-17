import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceCutOut
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.MonomialTermValuation
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

private theorem pow_nsmul_mem_polytopeMonoid {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {q : g.Eb × (Fin r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (n : ℕ) :
    ((q.1 ^ n, n • q.2) : g.Eb × (Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  rw [mem_polytopeMonoid_iff_monomialTermValuation_le_one]
  intro s
  rw [monomialTermValuation_pow]
  exact pow_le_one₀ zero_le (monomialTermValuation_le_one hq s)

private theorem pow_nsmul_mem_of_isFace {L : DiscreteSubfieldOver g B} {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {F' : Set (L.E × (Fin r → ℤ))} (hF : IsFace L t F')
    {f : L.E × (Fin r → ℤ)} (hf : f ∈ F') (n : ℕ) : ((f.1 ^ n, n • f.2) : L.E × (Fin r → ℤ)) ∈ F' := by
  induction n with
  | zero => simpa using hF.2.1
  | succ n ih =>
    have := (hF.2.2 _ (hF.1 ih) _ (hF.1 hf)).2 ⟨ih, hf⟩
    rwa [← pow_succ, ← succ_nsmul] at this

private theorem twistedNorm_pow_card_eq_prod (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (I : Finset (Fin m)) (τ : Fin r → g.Ebˣ)
    (hτ : ∀ i, τ i ^ I.card = ∏ s ∈ I, t s i) (q : L.E × (Fin r → ℤ)) :
    twistedNorm L τ q ^ I.card = ∏ s ∈ I, g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) := by
  have h1 : (∏ i, τ i ^ q.2 i : g.Ebˣ) ^ I.card = ∏ s ∈ I, ∏ i, t s i ^ q.2 i := by
    rw [← Finset.prod_pow, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_zpow, ← hτ i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  unfold twistedNorm
  rw [← map_pow, ← map_prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, ← Units.val_pow_eq_pow_val, h1, Units.coe_prod]
end

theorem faceCutOutByPoint : FaceCutOutByPoint.{u} := by
  intro kk _ g B L r m t hm F' hF
  classical
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨hsub, h1, hface⟩ := hF
  have hpi0 : L.subfieldUniformizer ≠ 0 := fun h => L.ne (congrArg Subtype.val h)
  have hpiM : ((L.subfieldUniformizer, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t :=
    ⟨PolytopeMonoid.const_mem_polytopeMonoid (vk := g.vE) (c := L.ϖ) L.lt.le, hpi0⟩
  by_cases hπ : ((L.subfieldUniformizer, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ F'
  · left
    refine Set.Subset.antisymm hsub fun q hq => ?_
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_polytopeMonoid (vk := g.vE) t L.lt (((q.1⁻¹ : L.E) : g.Eb), -q.2)
    have hq' : ((L.subfieldUniformizer ^ M * q.1⁻¹, -q.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
      refine ⟨?_, mul_ne_zero (pow_ne_zero _ hpi0) (inv_ne_zero hq.2)⟩
      change ((((L.subfieldUniformizer ^ M * q.1⁻¹ : L.E) : L.E) : g.Eb), -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
      have : (((L.subfieldUniformizer ^ M * q.1⁻¹ : L.E) : L.E) : g.Eb) = L.ϖ ^ M * ((q.1⁻¹ : L.E) : g.Eb) := by push_cast; rfl
      rw [this]; exact hM
    have hp := pow_nsmul_mem_of_isFace ⟨hsub, h1, hface⟩ hπ M
    refine ((hface q hq _ hq').1 ?_).1
    have e : ((q.1 * (L.subfieldUniformizer ^ M * q.1⁻¹), q.2 + -q.2) : L.E × (Fin r → ℤ)) = (L.subfieldUniformizer ^ M, M • (0 : Fin r → ℤ)) := by
      refine Prod.ext ?_ (by simp)
      have := hq.2
      change q.1 * (L.subfieldUniformizer ^ M * q.1⁻¹) = L.subfieldUniformizer ^ M
      field_simp
    rw [e]; exact hp
  right
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      subst h0
      have hinv : ((L.subfieldUniformizer⁻¹, (0 : Fin r → ℤ)) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := ⟨fun s => s.elim0, inv_ne_zero hpi0⟩
      refine hπ ((hface _ hpiM _ hinv).1 ?_).1
      have e : ((L.subfieldUniformizer * L.subfieldUniformizer⁻¹, (0 : Fin r → ℤ) + 0) : L.E × (Fin r → ℤ)) = (1, 0) := by
        rw [mul_inv_cancel₀ hpi0, add_zero]
      rw [e]; exact h1
    · exact h0
  let Fo : Set (g.Eb × (Fin r → ℤ)) := {q | q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t ∧ q.1 ≠ 0 ∧ ∃ q' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, q'.1 ≠ 0 ∧
    ∃ f ∈ F', (f.1 : g.Eb) = q.1 * q'.1 ∧ f.2 = q.2 + q'.2}
  have hFo : IsPolytopeMonoidFace g.vE t Fo := by
    refine ⟨fun q hq => ⟨hq.1, hq.2.1⟩, ?_, ?_, ?_⟩
    · exact ⟨PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, (1, 0), PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, (1, 0), h1, by simp, by simp⟩
    · intro q hq q' hq' hq0 hq0'
      constructor
      · rintro ⟨-, -, q'', hq'', hq0'', f, hf, e1, e2⟩
        dsimp only at e1 e2
        exact ⟨⟨hq, hq0, _, PolytopeMonoid.mul_mem_polytopeMonoid hq' hq'', mul_ne_zero hq0' hq0'', f, hf, by rw [e1]; ring, by rw [e2]; exact add_assoc _ _ _⟩,
          ⟨hq', hq0', _, PolytopeMonoid.mul_mem_polytopeMonoid hq hq'', mul_ne_zero hq0 hq0'', f, hf, by rw [e1]; ring, by rw [e2]; exact add_right_comm _ _ _ |>.trans (by rw [add_comm q.2 q''.2, add_comm _ q'.2, add_comm q''.2 q.2])⟩⟩
      · rintro ⟨⟨-, -, a, ha, ha0, f, hf, e1, e2⟩, ⟨-, -, b, hb, hb0, f', hf', e1', e2'⟩⟩
        refine ⟨PolytopeMonoid.mul_mem_polytopeMonoid hq hq', mul_ne_zero hq0 hq0', _, PolytopeMonoid.mul_mem_polytopeMonoid ha hb, mul_ne_zero ha0 hb0, _,
          (hface f (hsub hf) f' (hsub hf')).2 ⟨hf, hf'⟩, ?_, ?_⟩
        · push_cast; rw [e1, e1']; ring
        · dsimp only; rw [e2, e2']; abel
    · rintro c ⟨hc, hc0, q', hq', hq0', f, hf, e1, e2⟩
      dsimp only at e1 e2
      have hc1 : g.vE c ≤ 1 := by simpa using hc ⟨0, hm0⟩
      refine le_antisymm hc1 (not_lt.1 fun hlt => hπ ?_)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 L.ne)) hlt
      have hfn := pow_nsmul_mem_of_isFace ⟨hsub, h1, hface⟩ hf n
      have hh : ((f.1 ^ n / L.subfieldUniformizer, n • f.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
        refine ⟨?_, div_ne_zero (pow_ne_zero _ (hsub hf).2) hpi0⟩
        change ((((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb), n • f.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
        have hd : g.vE (c ^ n / L.ϖ) ≤ 1 := by
          rw [map_div₀, map_pow]
          exact div_le_one_of_le₀ hn.le zero_le
        have := PolytopeMonoid.mul_mem_polytopeMonoid (PolytopeMonoid.const_mem_polytopeMonoid (t := t) hd) (pow_nsmul_mem_polytopeMonoid hq' n)
        have e : ((((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb), n • f.2) =
            ((c ^ n / L.ϖ * q'.1 ^ n, (0 : Fin r → ℤ) + n • q'.2) : g.Eb × (Fin r → ℤ)) := by
          refine Prod.ext ?_ (by dsimp only; rw [e2, zero_add, zero_add])
          have : (((f.1 ^ n / L.subfieldUniformizer : L.E) : L.E) : g.Eb) = (f.1 : g.Eb) ^ n / L.ϖ := by push_cast; rfl
          dsimp only
          rw [this, e1, mul_pow]; ring
        rw [e]; exact this
      refine ((hface _ hpiM _ hh).1 ?_).1
      have e : ((L.subfieldUniformizer * (f.1 ^ n / L.subfieldUniformizer), (0 : Fin r → ℤ) + n • f.2) : L.E × (Fin r → ℤ)) = (f.1 ^ n, n • f.2) := by
        rw [mul_div_cancel₀ _ hpi0, zero_add]
      rw [e]; exact hfn
  obtain ⟨I, hI, hchar, -⟩ := faceCutOutByVertices g.Eb g.vE r m t Fo hm0 hFo
  have hFF : ∀ q ∈ polytopeMonoidNonzero L t, (q ∈ F' ↔ (((q.1 : g.Eb), q.2) : g.Eb × (Fin r → ℤ)) ∈ Fo) := by
    intro q hq
    have hq0 : (q.1 : g.Eb) ≠ 0 := fun h => hq.2 (Subtype.ext h)
    constructor
    · intro hqF
      exact ⟨hq.1, hq0, (1, 0), PolytopeMonoid.one_mem_polytopeMonoid, one_ne_zero, q, hqF, by simp, by simp⟩
    · rintro ⟨-, -, q', hq', hq0', f, hf, e1, e2⟩
      dsimp only at e1 e2
      have hq'' : ((f.1 / q.1, f.2 - q.2) : L.E × (Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
        refine ⟨?_, div_ne_zero (hsub hf).2 hq.2⟩
        change ((((f.1 / q.1 : L.E) : L.E) : g.Eb), f.2 - q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
        have e : ((((f.1 / q.1 : L.E) : L.E) : g.Eb), f.2 - q.2) = q' := by
          refine Prod.ext ?_ (by dsimp only; rw [e2]; abel)
          have : (((f.1 / q.1 : L.E) : L.E) : g.Eb) = (f.1 : g.Eb) / (q.1 : g.Eb) := by push_cast; rfl
          dsimp only
          rw [this, e1, mul_div_cancel_left₀ _ hq0]
        rw [e]; exact hq'
      refine ((hface q hq _ hq'').1 ?_).1
      have e : ((q.1 * (f.1 / q.1), q.2 + (f.2 - q.2)) : L.E × (Fin r → ℤ)) = f := by
        refine Prod.ext ?_ (by dsimp only; abel)
        dsimp only
        rw [mul_div_cancel₀ _ hq.2]
      rw [e]; exact hf
  have hN : 0 < I.card := Finset.card_pos.2 hI
  have hroot : ∀ i : Fin r, ∃ x : g.Ebˣ, x ^ I.card = ∏ s ∈ I, t s i := by
    intro i
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (((∏ s ∈ I, t s i : g.Ebˣ) : g.Ebˣ) : g.Eb) hN
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hN.ne'] at hx
      exact Units.ne_zero _ hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hx])⟩
  choose τ hτ using hroot
  refine ⟨τ, fun q hq => ?_, fun q hq => ?_⟩
  · have h := twistedNorm_pow_card_eq_prod L t I τ hτ q
    have h2 : twistedNorm L τ q ^ I.card ≤ 1 := by
      rw [h]; exact Finset.prod_le_one' fun s _ => hq s
    exact (pow_le_one_iff hN.ne').1 h2
  · have hq0 : (q.1 : g.Eb) ≠ 0 := fun h => hq.2 (Subtype.ext h)
    rw [hFF q hq, hchar _ hq.1 hq0, ← pow_eq_one_iff_of_nonneg (zero_le (a := twistedNorm L τ q)) hN.ne', twistedNorm_pow_card_eq_prod L t I τ hτ q,
      Finset.prod_eq_one_iff_of_le_one' fun s _ => hq.1 s]

end Desingularization.SemistableReduction.LevelIdeals
