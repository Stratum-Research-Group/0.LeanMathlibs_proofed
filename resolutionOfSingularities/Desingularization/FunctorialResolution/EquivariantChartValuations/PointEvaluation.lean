import Desingularization.FunctorialResolution.EquivariantChartValuations.RegularValues
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

theorem eval_identity_mul_eq {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hact : IsRationalAction ρ α) (A : Subalgebra k K) {f : K}
    {P Q : MvPolynomial (Coordinate r L) A} (e : α f * Desingularization.Functorial.StableCharts.toFunctionField r L A Q = Desingularization.Functorial.StableCharts.toFunctionField r L A P) :
    ((eval identityValue P : A) : K) = f * ((eval identityValue Q : A) : K) := by
  obtain ⟨hrep, -⟩ := hact
  obtain ⟨P₀, Q₀, hQ₀, e₀, hv₀⟩ := hrep f
  have key : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
      (MvPolynomial.map A.val.toRingHom P * Q₀) =
      algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
      (MvPolynomial.map A.val.toRingHom Q * P₀) := by
    have hP : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
        (MvPolynomial.map A.val.toRingHom P) = Desingularization.Functorial.StableCharts.toFunctionField r L A P := rfl
    have hQ : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
        (MvPolynomial.map A.val.toRingHom Q) = Desingularization.Functorial.StableCharts.toFunctionField r L A Q := rfl
    rw [map_mul, map_mul, hP, hQ, ← e, ← e₀]
    ring
  have key' : MvPolynomial.map A.val.toRingHom P * Q₀ = MvPolynomial.map A.val.toRingHom Q * P₀ :=
    IsFractionRing.injective (MvPolynomial (Coordinate r L) K)
      (FractionRing (MvPolynomial (Coordinate r L) K)) key
  have hev := congrArg (eval identityValue) key'
  simp only [map_mul, eval_identity_map, hv₀] at hev
  have hev' : ((eval identityValue P : A) : K) * eval identityValue Q₀ =
      (f * ((eval identityValue Q : A) : K)) * eval identityValue Q₀ := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val, mul_comm, mul_left_comm,
      mul_assoc] using hev
  exact mul_right_cancel₀ hQ₀ hev'

noncomputable def evalAtPoint (r L : ℕ) (A : Subalgebra k K) (y : A →ₐ[k] HahnRing κ) : MvPolynomial (Coordinate r L) A →+* HahnRing κ :=
  eval₂Hom y.toRingHom identityValue

theorem evalAtPoint_apply (A : Subalgebra k K) (y : A →ₐ[k] HahnRing κ) (P : MvPolynomial (Coordinate r L) A) :
    evalAtPoint r L A y P = y (eval identityValue P) := by
  have h := eval_identity_map (r := r) (L := L) y.toRingHom P
  rw [MvPolynomial.eval_map] at h
  simpa [evalAtPoint] using h

noncomputable def residueHom : HahnRing κ →+* κ where
  toFun := residue
  map_one' := residue_one
  map_mul' := residue_mul
  map_zero' := by simp [residue]
  map_add' := residue_add

noncomputable def pointIdeal {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) : Ideal A :=
  RingHom.ker ((residueHom (κ := κ)).comp y.toRingHom)

theorem pointIdeal_isPrime {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) : (pointIdeal y).IsPrime := by
  unfold pointIdeal
  exact RingHom.ker_isPrime _

theorem notMem_pointIdeal_iff {A : Subalgebra k K} (y : A →ₐ[k] HahnRing κ) (a : A) : a ∉ pointIdeal y ↔ IsUnit (y a) := by
  unfold pointIdeal
  rw [RingHom.mem_ker, RingHom.comp_apply]
  show ¬ residue (y a) = 0 ↔ _
  rw [residue_eq_zero_iff, norm_lt_one_iff_not_isUnit, not_not]

theorem hasRegularValue_action_evalAtPoint {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hact : IsRationalAction ρ α) {ι Λ : Type} [Fintype Λ]
    {A : ι → Subalgebra k K} {ci cj : Λ → ι} {h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hch : IsChartCover α A ci cj h) {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hAX : ∀ i, _root_.Desingularization.LogRegularModels.spec (A i) ⊆ X) (i : ι) (y : A i →ₐ[k] HahnRing κ) (a : A i) :
    HasRegularValue (A i) (evalAtPoint r L (A i) y) (α a) (y a) := by
  classical
  have hp : (pointIdeal y).IsPrime := pointIdeal_isPrime y
  obtain ⟨hcov1, hcov2, hcov3⟩ := hch
  
  have uniq : ∀ {c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v v' : A i}, Desingularization.Functorial.StableCharts.HasValueAtIdentity (A i) c v →
      Desingularization.Functorial.StableCharts.HasValueAtIdentity (A i) c v' → v = v' := by
    rintro c v v' ⟨P, N, hP, rfl⟩ ⟨P', N', hP', rfl⟩
    have hEq : Desingularization.Functorial.StableCharts.toFunctionField r L (A i) (P * determinant r L (A i) ^ N') =
        Desingularization.Functorial.StableCharts.toFunctionField r L (A i) (P' * determinant r L (A i) ^ N) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← hP, ← hP']
      ring
    have h2 := congrArg (eval identityValue) (Desingularization.Functorial.StableCharts.toFunctionField_injective (A i) hEq)
    simpa [Desingularization.Functorial.StableCharts.det_eval_identity] using h2
  
  have hw : ∃ w, ci w = i ∧ ∃ H : MvPolynomial (Coordinate r L) (A i), ∃ m : ℕ,
      h w * Desingularization.Functorial.StableCharts.toFunctionField r L (A i) (determinant r L (A i)) ^ m = Desingularization.Functorial.StableCharts.toFunctionField r L (A i) H ∧
        eval identityValue H ∉ pointIdeal y := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc, hsum⟩ := hcov2 i
    have key : ∃ v ∈ pointIdeal y, Desingularization.Functorial.StableCharts.HasValueAtIdentity (A i) (∑ w with ci w = i, c w * h w) v := by
      refine Finset.sum_induction _ (fun F => ∃ v ∈ pointIdeal y, Desingularization.Functorial.StableCharts.HasValueAtIdentity (A i) F v) ?_ ?_ ?_
      · rintro F G ⟨v, hv, hF⟩ ⟨v', hv', hG⟩
        exact ⟨v + v', add_mem hv hv', Desingularization.Functorial.StableCharts.hasValueAtIdentity_add hF hG⟩
      · exact ⟨0, zero_mem _, 0, 0, by simp, by simp⟩
      · intro w hw
        have hwi : ci w = i := (Finset.mem_filter.1 hw).2
        obtain ⟨vc, hvc⟩ := Desingularization.Functorial.StableCharts.exists_hasValueAtIdentity (hc w)
        have hhw : h w ∈ coordinateRing r L (A i) := hwi ▸ hcov1 w
        obtain ⟨vh, H, m, hH, rfl⟩ := Desingularization.Functorial.StableCharts.exists_hasValueAtIdentity hhw
        exact ⟨vc * eval identityValue H, Ideal.mul_mem_left _ _ (hne w hwi H m hH),
          Desingularization.Functorial.StableCharts.hasValueAtIdentity_mul hvc ⟨H, m, hH, rfl⟩⟩
    obtain ⟨v, hv, hV⟩ := key
    rw [hsum] at hV
    have h1 : Desingularization.Functorial.StableCharts.HasValueAtIdentity (A i) (1 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) 1 := ⟨1, 0, by simp, by simp⟩
    have hv1 : v = 1 := uniq hV h1
    exact hp.ne_top ((Ideal.eq_top_iff_one _).2 (hv1 ▸ hv))
  obtain ⟨w₀, hw₀, H, m, hH, hHp⟩ := hw
  subst hw₀
  set p := pointIdeal y with hpdef
  
  have hrep : ∀ f ∈ A (cj w₀), ∃ P Q : MvPolynomial (Coordinate r L) (A (ci w₀)),
      eval identityValue Q ∉ p ∧ α f * Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) Q = Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) P := by
    intro f hf
    obtain ⟨P, N, hPN⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_of_mem_away (A (ci w₀)) hH (hcov3 w₀ f hf)
    refine ⟨P, (determinant r L (A (ci w₀)) * H) ^ N, ?_, by rw [map_pow]; exact hPN⟩
    intro hmem
    have hs := hp.mem_of_pow_mem N (by simpa only [map_pow] using hmem)
    rw [map_mul, Desingularization.Functorial.StableCharts.det_eval_identity, one_mul] at hs
    exact hHp hs
  have hne0 : ∀ b : A (ci w₀), b ∉ p → (b : K) ≠ 0 := by
    intro b hb h0
    exact hb (by rw [show b = 0 from Subtype.ext h0]; exact zero_mem _)
  set R := Desingularization.LogRegularModels.localizationAt (A (ci w₀)) p with hRdef
  have hloc := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp
  have hAR : A (ci w₀) ≤ R := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hp).1
  have hinv : ∀ b : A (ci w₀), b ∉ p → (b : K)⁻¹ ∈ R := by
    intro b hb
    have hu := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_div_localizationAt hp (a := 1) (b := b) (fun h1 => hp.ne_top ((Ideal.eq_top_iff_one _).2 h1)) hb
    simpa using hu.1
  have hBR : A (cj w₀) ≤ R := by
    intro f hf
    obtain ⟨P, Q, hQ, e⟩ := hrep f hf
    have hrel := eval_identity_mul_eq hact (A (ci w₀)) e
    have hf' : f = (eval identityValue P : A (ci w₀)) * ((eval identityValue Q : A (ci w₀)) : K)⁻¹ := by
      rw [hrel, mul_assoc, mul_inv_cancel₀ (hne0 _ hQ), mul_one]
    rw [hf']
    exact R.mul_mem (hAR (eval identityValue P).2) (hinv _ hQ)
  obtain ⟨R', ⟨hR'spec, hdom⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hloc hBR
  haveI : IsLocalRing R := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 hloc
  obtain ⟨O, hO, hOR⟩ := Desingularization.Functorial.StableCharts.exists_valuationRing_dominates R
  have hRX : R ∈ X := hAX (ci w₀) ⟨p, hp, rfl⟩
  have hR'X : R' ∈ X := hAX (cj w₀) hR'spec
  have hRR' : R = R' := hX.2 R hRX R' hR'X O hO hOR (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR hdom)
  obtain ⟨-, hfrac⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'spec).2
  obtain ⟨b, hb, d, hd, hdu, hx⟩ := hfrac (a : K) (hRR' ▸ hAR a.2)
  rw [← hRR'] at hdu
  obtain ⟨Pb, Qb, hQb, eb⟩ := hrep b hb
  obtain ⟨Pd, Qd, hQd, ed⟩ := hrep d hd
  have hPd : eval identityValue Pd ∉ p := by
    intro hmem
    have hnu := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp _).1 hmem
    have hQu : Desingularization.LogRegularModels.IsUnitIn R ((eval identityValue Qd : A (ci w₀)) : K) := by
      by_contra hc
      exact hQd ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hp _).2 hc)
    apply hnu
    rw [eval_identity_mul_eq hact (A (ci w₀)) ed]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hdu hQu
  have had : α (a : K) * α d = α b := by
    rw [← map_mul, hx, div_mul_cancel₀ _ hdu.2.1]
  have heq : α (a : K) * Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) (Qb * Pd) = Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) (Pb * Qd) := by
    calc α (a : K) * Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) (Qb * Pd)
        = (α (a : K) * α d) * Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) Qb * Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) Qd := by
          rw [map_mul, ← ed]; ring
      _ = Desingularization.Functorial.StableCharts.toFunctionField r L (A (ci w₀)) (Pb * Qd) := by
          rw [had, eb, map_mul]
  have hQ : eval identityValue (Qb * Pd) ∉ p := by
    rw [map_mul]
    intro hmem
    exact (hp.mem_or_mem hmem).elim hQb hPd
  refine ⟨Pb * Qd, Qb * Pd, heq, ?_, ?_⟩
  · rw [evalAtPoint_apply]
    exact (notMem_pointIdeal_iff y _).1 hQ
  · rw [evalAtPoint_apply, evalAtPoint_apply]
    have hrel := eval_identity_mul_eq hact (A (ci w₀)) heq
    have hrel' : eval identityValue (Pb * Qd) = a * eval identityValue (Qb * Pd) :=
      Subtype.ext (by simpa using hrel)
    rw [hrel', map_mul]

end Desingularization.FunctorialResolution.EquivariantChartValuations
