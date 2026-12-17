import Desingularization.SemistableReduction.WeightedGaussCompletion.SupNormPreservation
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] (R : Subring P) (ψ : P → P)
  (h1 : ψ 1 = 1) (hadd : ∀ a ∈ R, ∀ b ∈ R, ψ (a + b) = ψ a + ψ b)
  (hmul : ∀ a ∈ R, ∀ b ∈ R, ψ (a * b) = ψ a * ψ b) (hiso : ∀ a ∈ R, ‖ψ a‖ = ‖a‖)

lemma exists_div_eq_of_mem_closure {x : P} (hx : x ∈ Subfield.closure (R : Set P)) :
    ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ a / b = x := by
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  by_cases hb0 : b = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hb0]⟩
  · exact ⟨a, ha, b, hb, hb0, rfl⟩

include hiso in
lemma apply_ne_zero_of_mem {b : P} (hb : b ∈ R) (hb0 : b ≠ 0) : ψ b ≠ 0 := by
  intro h
  have := hiso b hb
  rw [h, norm_zero] at this
  exact hb0 (norm_eq_zero.1 this.symm)

include hmul hiso in
lemma apply_div_apply_eq_of_div_eq {a b a' b' : P} (ha : a ∈ R) (hb : b ∈ R) (ha' : a' ∈ R) (hb' : b' ∈ R)
    (hb0 : b ≠ 0) (hb0' : b' ≠ 0) (h : a / b = a' / b') : ψ a / ψ b = ψ a' / ψ b' := by
  rw [div_eq_div_iff hb0 hb0'] at h
  rw [div_eq_div_iff (apply_ne_zero_of_mem R ψ hiso hb hb0) (apply_ne_zero_of_mem R ψ hiso hb' hb0'),
    ← hmul a ha b' hb', ← hmul a' ha' b hb, h]

include h1 hadd hmul hiso in
theorem exists_isometric_ringHom_closure_extend : ∃ σ : Subfield.closure (R : Set P) →+* P, (∀ x, ‖σ x‖ = ‖(x : P)‖) ∧
    ∀ y (hy : y ∈ R), σ ⟨y, Subfield.subset_closure hy⟩ = ψ y := by
  have hrep : ∀ x : Subfield.closure (R : Set P), ∃ ab : P × P, ab.1 ∈ R ∧ ab.2 ∈ R ∧ ab.2 ≠ 0 ∧
      ab.1 / ab.2 = x := fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_div_eq_of_mem_closure R x.2
    exact ⟨(a, b), ha, hb, hb0, e⟩
  choose ab hab using hrep
  have key : ∀ (x : Subfield.closure (R : Set P)) (a b : P), a ∈ R → b ∈ R → b ≠ 0 → a / b = (x : P) →
      ψ (ab x).1 / ψ (ab x).2 = ψ a / ψ b := fun x a b ha hb hb0 e =>
    apply_div_apply_eq_of_div_eq R ψ hmul hiso (hab x).1 (hab x).2.1 ha hb (hab x).2.2.1 hb0 ((hab x).2.2.2.trans e.symm)
  have h0 : ψ 0 = 0 := by
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hne := fun b (hb : b ∈ R) (hb0 : b ≠ 0) => apply_ne_zero_of_mem R ψ hiso hb hb0
  refine ⟨{ toFun := fun x => ψ (ab x).1 / ψ (ab x).2, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · show ψ (ab 1).1 / ψ (ab 1).2 = 1
    rw [key 1 1 1 (one_mem _) (one_mem _) one_ne_zero (by simp), h1, div_one]
  · intro x y
    show ψ (ab (x * y)).1 / ψ (ab (x * y)).2 = ψ (ab x).1 / ψ (ab x).2 * (ψ (ab y).1 / ψ (ab y).2)
    obtain ⟨ha, hb, hb0, ex⟩ := hab x
    obtain ⟨hc, hd, hd0, ey⟩ := hab y
    rw [key (x * y) ((ab x).1 * (ab y).1) ((ab x).2 * (ab y).2) (mul_mem ha hc) (mul_mem hb hd)
      (mul_ne_zero hb0 hd0) (by rw [Subfield.coe_mul, ← ex, ← ey, div_mul_div_comm]),
      hmul _ ha _ hc, hmul _ hb _ hd, div_mul_div_comm]
  · show ψ (ab 0).1 / ψ (ab 0).2 = 0
    rw [key 0 0 1 (zero_mem _) (one_mem _) one_ne_zero (by simp), h0, zero_div]
  · intro x y
    show ψ (ab (x + y)).1 / ψ (ab (x + y)).2 = ψ (ab x).1 / ψ (ab x).2 + ψ (ab y).1 / ψ (ab y).2
    obtain ⟨ha, hb, hb0, ex⟩ := hab x
    obtain ⟨hc, hd, hd0, ey⟩ := hab y
    rw [key (x + y) ((ab x).1 * (ab y).2 + (ab x).2 * (ab y).1) ((ab x).2 * (ab y).2)
      (add_mem (mul_mem ha hd) (mul_mem hb hc)) (mul_mem hb hd) (mul_ne_zero hb0 hd0)
      (by rw [Subfield.coe_add, ← ex, ← ey, div_add_div _ _ hb0 hd0]),
      hadd _ (mul_mem ha hd) _ (mul_mem hb hc), hmul _ ha _ hd, hmul _ hb _ hc, hmul _ hb _ hd,
      div_add_div _ _ (hne _ hb hb0) (hne _ hd hd0)]
  · intro x
    show ‖ψ (ab x).1 / ψ (ab x).2‖ = _
    obtain ⟨ha, hb, hb0, ex⟩ := hab x
    rw [norm_div, hiso _ ha, hiso _ hb, ← norm_div, ex]
  · intro y hy
    show ψ (ab _).1 / ψ (ab _).2 = _
    rw [key _ y 1 hy (one_mem _) one_ne_zero (div_one y), h1, div_one]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n j m : ℕ}

theorem exists_algEquiv_isometry_eq_evalAt_expansion (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) (hR : RestrictionIsometric.{u} k p) [CompleteSpace P]
    (T : HullSetting p η n 0 j m) (hEssFiniteType : Algebra.EssFiniteType k K) (N : Subfield P)
    (hN : ∀ (x : T.KK) I, coeff I (T.restriction x) ∈ N) {z : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hG : ∀ G : MvPolynomial (Fin m) P, (∀ I, G.coeff I ∈ N) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval z G‖) :
    ∃ g₀ : P ≃ₐ[k] P, (∀ x, ‖g₀ x‖ = ‖x‖) ∧ (∀ x ∈ T.K', g₀ x = x) ∧
      ∀ h : K, g₀ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (T.H.ex ⟨h, trivial⟩) := by
  classical
  obtain ⟨hring, hiso, hK', hAAKK, hrestr⟩ := hR K P η n 0 j m T hEssFiniteType
  let R : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)
  have hRAA : ∀ y ∈ R, y ∈ T.adjoinClosure := fun y hy => subset_closure hy
  have hRKK : ∀ y ∈ R, y ∈ T.KK := fun y hy => hAAKK y (hRAA y hy)
  let ψ : P → P := fun y => if hy : y ∈ T.KK then Desingularization.NonarchimedeanAnalysis.evalTsum z (T.restriction ⟨y, hy⟩) else 0
  have hψ : ∀ y (hy : y ∈ T.KK), ψ y = Desingularization.NonarchimedeanAnalysis.evalTsum z (T.restriction ⟨y, hy⟩) := fun y hy => dif_pos hy
  have hK'ψ : ∀ y ∈ T.K', ψ y = y := fun y hy => by
    rw [hψ y (T.le₂ hy), hK' ⟨y, T.le₂ hy⟩ hy, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  have h1 : ψ 1 = 1 := hK'ψ 1 (one_mem _)
  have hadd : ∀ a ∈ R, ∀ b ∈ R, ψ (a + b) = ψ a + ψ b := by
    intro a ha b hb
    rw [hψ _ (hRKK _ (add_mem ha hb)), hψ a (hRKK a ha), hψ b (hRKK b hb),
      show (⟨a + b, hRKK _ (add_mem ha hb)⟩ : T.KK) = ⟨a, hRKK a ha⟩ + ⟨b, hRKK b hb⟩ from rfl,
      (hring _ _).1, Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_add_of_isRestricted hz (hrestr ⟨a, hRKK a ha⟩ (hRAA a ha)) (hrestr ⟨b, hRKK b hb⟩ (hRAA b hb))]
  have hmul : ∀ a ∈ R, ∀ b ∈ R, ψ (a * b) = ψ a * ψ b := by
    intro a ha b hb
    rw [hψ _ (hRKK _ (mul_mem ha hb)), hψ a (hRKK a ha), hψ b (hRKK b hb),
      show (⟨a * b, hRKK _ (mul_mem ha hb)⟩ : T.KK) = ⟨a, hRKK a ha⟩ * ⟨b, hRKK b hb⟩ from rfl,
      (hring _ _).2, Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_mul_of_isRestricted hz (hrestr ⟨a, hRKK a ha⟩ (hRAA a ha)) (hrestr ⟨b, hRKK b hb⟩ (hRAA b hb))]
  have hisoR : ∀ a ∈ R, ‖ψ a‖ = ‖a‖ := by
    intro a ha
    rw [hψ a (hRKK a ha)]
    obtain ⟨hb, hc, hs⟩ := hiso ⟨a, hRKK a ha⟩
    refine le_antisymm ((norm_evalAt_le_supNorm hz hb).trans (le_of_eq hs)) ?_
    have := norm_coeff_le_norm_evalAt N hz hG (hrestr ⟨a, hRKK a ha⟩ (hRAA a ha)) (hN _) 0
    rwa [coeff_zero_eq_constantCoeff_apply, hc] at this
  obtain ⟨σ, hσiso, hσ⟩ := exists_isometric_ringHom_closure_extend R ψ h1 hadd hmul hisoR
  have hMKK : Subfield.closure (R : Set P) ≤ T.KK := Subfield.closure_le.2 fun y hy => hRKK y hy
  have hcard : #(Subfield.closure (R : Set P)) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (Cardinal.mk_le_mk_of_subset hMKK).trans_lt T.small.1
  have hMaxi : Desingularization.SemistableReduction.UniversalPolydiscs.IsMaximalValuedField P := ⟨T.big.ac, T.big.sph, T.big.onto⟩
  obtain ⟨g, hgiso, hgσ⟩ := hU P hMaxi _ σ hσiso (Or.inl ⟨T.small.2, hcard⟩)
  have hgR : ∀ y ∈ R, g y = ψ y := fun y hy => by
    have := hgσ ⟨y, Subfield.subset_closure hy⟩
    rw [hσ y hy] at this
    exact this
  have hk : ∀ c : k, g (algebraMap k P c) = algebraMap k P c := fun c => by
    rw [hgR _ (Subring.subset_closure (Or.inl (T.le₁ (T.P₀_k c)))), hK'ψ _ (T.le₁ (T.P₀_k c))]
  refine ⟨AlgEquiv.ofRingEquiv (f := g) hk, hgiso, fun x hx => ?_, fun h => ?_⟩
  · show g x = x
    rw [hgR x (Subring.subset_closure (Or.inl hx)), hK'ψ x hx]
  · show g (η h) = _
    rw [hgR _ (Subring.subset_closure (Or.inr ⟨h, rfl⟩)), hψ _ (T.L_le h)]
    show Desingularization.NonarchimedeanAnalysis.evalTsum z (subst T.lift (T.taylor _)) = _
    rw [T.lift_L h]

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
