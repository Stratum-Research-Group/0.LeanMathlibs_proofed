import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DerivationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecialFiberResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodOfHorizontalPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TranscendenceDegreeOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PointDimensionFormula
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialsOverResidueConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfHorizontalPoint IsLocalRing
universe u

theorem perfectField_quotient_bot (k : Type u) [Field k] [PerfectField k] :
    @PerfectField (k ⧸ (⊥ : Ideal k)) (@Ideal.Quotient.field k _ ⊥ Ideal.bot_isMaximal) := by
  letI : Field (k ⧸ (⊥ : Ideal k)) := @Ideal.Quotient.field k _ ⊥ Ideal.bot_isMaximal
  obtain ⟨p, hp⟩ := ExpChar.exists k
  haveI := hp
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal k)) := RingHom.injective _
  haveI : ExpChar (k ⧸ (⊥ : Ideal k)) p := expChar_of_injective_ringHom hinj p
  haveI : PerfectRing (k ⧸ (⊥ : Ideal k)) p := PerfectRing.ofSurjective _ p fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := surjective_frobenius k p a
    exact ⟨Ideal.Quotient.mk _ b, by rw [frobenius_def, ← map_pow, ← frobenius_def, hb]⟩
  exact PerfectRing.toPerfectField _ p

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact R.pow_mem h.2.2 n⟩

theorem zpow_mem_of_isUnitIn {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) (l : ℤ) : x ^ l ∈ R := by
  cases l with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact R.pow_mem h.1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem h.2.2 _

theorem radical_eq_of_isUnitIn_mem_span {R : Subalgebra vk.integer K} {S : Set K} {u : K} (hu : IsUnitIn R u) (hS : u ∈ span R S) : radical R S = (R : Set K) := by
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, 1, ?_⟩⟩
  have h1 : x ^ 1 = (x * u⁻¹) * u := by rw [pow_one, mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
  rw [h1]
  exact Submodule.smul_mem _ (⟨_, R.mul_mem h hu.2.2⟩ : R) hS
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

set_option maxHeartbeats 1000000 in
theorem goodOfHorizontalPoint_of_invariantChartComapIsChart (hb : SpecLocalizationProperties vk) (hGL : InvariantChartComapIsChart vk) : GoodOfHorizontalPoint vk := by
  intro K K' _ _ _ _ i μ E M c g hTS R' hR' hgood hhor
  classical
  obtain ⟨ht, htop, hM, hE, hinv, hu, hgE, hg0, hμE, hgμ⟩ := hTS
  obtain ⟨C⟩ := hgood
  obtain ⟨hchart0, -, hcl3, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : Subalgebra vk.integer K, R₀ = R'.comap (i.restrictScalars vk.integer) := ⟨_, rfl⟩
  rw [← hR₀]
  have hPt0 : IsPoint R₀ := ⟨_, hchart0, hR₀ ▸ hcl3 R' hR'⟩
  have hPt' : IsPoint R' := ⟨E, hE, hR'⟩
  obtain ⟨hloc', -, -, -, -, -, -⟩ := hb.pt hPt'
  obtain ⟨hloc0, -, -, -, -, -, hess0⟩ := hb.pt hPt0
  haveI : IsLocalRing R' := hb.loc_iff.1 hloc'
  haveI : IsLocalRing R₀ := hb.loc_iff.1 hloc0
  have hER' : E ≤ R' := ((hb.spec_iff.1 hR').2).1
  have hmem0 : ∀ a : K, a ∈ R₀ ↔ i a ∈ R' := fun a => by rw [hR₀]; exact Iff.rfl
  have hle : ∀ a ∈ R₀, i a ∈ R' := fun a ha => (hmem0 a).1 ha
  have hϖ0 : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hϖ1 : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hkR' : ∀ a : k, algebraMap k K' a ∈ R' := by
    intro a
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact R'.zero_mem
    rcases le_or_gt (vk a) 1 with h1 | h1
    · exact R'.algebraMap_mem (⟨a, h1⟩ : vk.integer)
    · have h2 : vk a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
      have hx : algebraMap k K' a⁻¹ ∈ R' := R'.algebraMap_mem (⟨a⁻¹, h2.le⟩ : vk.integer)
      have hU : IsUnitIn R' (algebraMap k K' a⁻¹) := by
        by_contra hU
        exact hhor ⟨a⁻¹, inv_ne_zero ha0, h2, hx, hU⟩
      have h3 := hU.2.2
      rwa [map_inv₀, inv_inv] at h3
  have hkR₀ : ∀ a : k, algebraMap k K a ∈ R₀ := fun a => by rw [hmem0, AlgHom.commutes]; exact hkR' a
  have hcU' : ∀ a : k, a ≠ 0 → IsUnitIn R' (algebraMap k K' a) := fun a ha =>
    ⟨hkR' a, (_root_.map_ne_zero _).2 ha, by rw [← map_inv₀]; exact hkR' _⟩
  have hcU0 : ∀ a : k, a ≠ 0 → IsUnitIn R₀ (algebraMap k K a) := fun a ha =>
    ⟨hkR₀ a, (_root_.map_ne_zero _).2 ha, by rw [← map_inv₀]; exact hkR₀ _⟩
  have hm0 : C.m = 0 := by
    by_contra h0
    have hpos : 0 < C.m := Nat.pos_of_ne_zero h0
    have hϖ : algebraMap k K' (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn R' := by
      rw [C.maxl]
      refine Submodule.subset_span (Or.inl ⟨(Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hϖ1.le, hϖ0, fun hcon => ?_, ?_⟩)
      · have h1 := hcon ⟨0, hpos⟩
        simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h1
        have h3 : vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ0
        exact absurd h1 (not_le.2 ((one_lt_inv₀ (pos_iff_ne_zero.2 h3)).2 hϖ1))
      · simp [monomialTerm]
    exact hϖ.2 (hcU' _ hϖ0)
  have hr0 : C.r = 0 := (C.hor hm0).1
  have hall : ∀ q : k × (Fin C.r → ℤ), q ∈ polytopeMonoid vk C.t := fun q s => absurd s.2 (by omega)
  have hgU : IsUnitIn R' (i g) := by
    obtain ⟨ϖ, hϖn, -, hrad⟩ := C.bdry
    have h1 : (1 : K') ∈ radical R' {algebraMap k K' ϖ} := by
      rw [radical_eq_of_isUnitIn_mem_span (S := {algebraMap k K' ϖ}) (hcU' ϖ hϖn) (Submodule.subset_span (Set.mem_singleton _))]
      exact R'.one_mem
    rw [← hrad] at h1
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    have h2 : (1 : K') ∈ span R' {i g} :=
      (Submodule.span_le.2 (fun x hx => hx) : Submodule.span R' (principalIdeal (i g) R') ≤ Submodule.span R' {i g}) hn
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
    have ha' : (a : K') * i g = 1 := ha
    exact ⟨hER' hgE, (_root_.map_ne_zero i).2 hg0, by rw [← eq_inv_of_mul_eq_one_left ha']; exact a.2⟩
  have hμU : IsUnitIn R' μ := by
    obtain ⟨-, n, hn⟩ := hgμ
    obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.1 hn
    have hb'' : (b : K') * μ = i g ^ n := hb'
    have hgn := isUnitIn_pow hgU n
    have hμ0 : μ ≠ 0 := fun h => hgn.2.1 (by rw [← hb'', h, mul_zero])
    have hb0 : (b : K') ≠ 0 := fun h => hgn.2.1 (by rw [← hb'', h, zero_mul])
    have h1 : μ⁻¹ = b * (i g ^ n)⁻¹ := by rw [← hb'', mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    exact ⟨hER' hμE, hμ0, by rw [h1]; exact R'.mul_mem (hER' b.2) hgn.2.2⟩
  have hμ0 : μ ≠ 0 := hμU.2.1
  have hgU0 : IsUnitIn R₀ g := ⟨(hmem0 g).2 hgU.1, hg0, by rw [hmem0, map_inv₀]; exact hgU.2.2⟩
  have hrepS : ∀ f ∈ Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g},
      ∃ (N : ℕ) (p : Polynomial R₀), μ ^ N * f = polynomialEvalAlgHom i μ R₀ p := by
    intro f hf'
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨hxE, l, a, rfl⟩ := hx
      have ha : a ∈ R₀ := by
        rw [hmem0]
        have h1 : i a = i a * μ ^ l * μ ^ (-l) := by
          rw [mul_assoc, ← zpow_add₀ hμ0, add_neg_cancel, zpow_zero, mul_one]
        rw [h1]; exact R'.mul_mem (hER' hxE) (zpow_mem_of_isUnitIn hμU _)
      refine ⟨(-l).toNat, Polynomial.C ⟨a, ha⟩ * Polynomial.X ^ l.toNat, ?_⟩
      rw [map_mul, map_pow, polynomialEvalAlgHom_C, polynomialEvalAlgHom_X]
      have h1 : μ ^ (-l).toNat * μ ^ l = μ ^ l.toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hμ0]
        congr 1
        have := Int.toNat_sub_toNat_neg l
        omega
      linear_combination (i a) * h1
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N1, p1, h1⟩ := hx
      obtain ⟨N2, p2, h2⟩ := hy
      exact ⟨N1 + N2, Polynomial.X ^ N2 * p1 + Polynomial.X ^ N1 * p2, by
        rw [map_add, map_mul, map_mul, map_pow, map_pow, polynomialEvalAlgHom_X, ← h1, ← h2]; ring⟩
    | smul a x _ hx =>
      obtain ⟨N, p, h⟩ := hx
      exact ⟨N, a • p, by rw [map_smul, ← h, mul_smul_comm]⟩
  have hrepE : ∀ f ∈ E, ∃ (N : ℕ) (p : Polynomial R₀), μ ^ N * f = polynomialEvalAlgHom i μ R₀ p := fun f hf => hrepS f (hinv f hf)
  have hloc : ∀ x ∈ R', ∃ p q : Polynomial R₀, IsUnitIn R' (polynomialEvalAlgHom i μ R₀ q) ∧ x = polynomialEvalAlgHom i μ R₀ p / polynomialEvalAlgHom i μ R₀ q := by
    intro x hx
    obtain ⟨a, ha, b, hb', hbu, hab⟩ := ((hb.spec_iff.1 hR').2).2 x hx
    obtain ⟨Na, pa, hpa⟩ := hrepE a ha
    obtain ⟨Nb, pb, hpb⟩ := hrepE b hb'
    refine ⟨Polynomial.X ^ Nb * pa, Polynomial.X ^ Na * pb, ?_, ?_⟩
    · rw [map_mul, map_pow, polynomialEvalAlgHom_X, ← hpb]
      exact RegularityOfSemistableCharts.isUnitIn_mul R' (isUnitIn_pow hμU _) (RegularityOfSemistableCharts.isUnitIn_mul R' (isUnitIn_pow hμU _) hbu)
    · rw [map_mul, map_mul, map_pow, map_pow, polynomialEvalAlgHom_X, ← hpa, ← hpb, mul_left_comm (μ ^ Na),
        mul_div_mul_left _ _ (pow_ne_zero _ hμ0), mul_div_mul_left _ _ (pow_ne_zero _ hμ0)]
      exact hab
  letI : Algebra k R₀ := ((algebraMap k K).codRestrict R₀ hkR₀).toAlgebra
  haveI : IsScalarTower vk.integer k R₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType vk.integer R₀ := hess0
  haveI : Algebra.EssFiniteType k R₀ := Algebra.EssFiniteType.of_comp vk.integer k R₀
  have hzs := exists_residue_coords_derivations_of_essFiniteType (O := k) (Z := R₀) (⊥ : Ideal k) (h𝔪 := Ideal.bot_isMaximal) (perfectField_quotient_bot k)
    (fun a ha => by rw [(Ideal.mem_bot).1 ha, map_zero]; exact Ideal.zero_mem _) ∅ (Set.empty_subset _)
    (fun a ha => by rw [(Ideal.mem_bot).1 ha, map_zero]; exact Ideal.zero_mem _)
  obtain ⟨κ, iF, iA, r, hker, hsurj, d, w, hi, hii, t, D, hP, -, hind, y, hy⟩ := hzs
  have hmax0 : ∀ f : R₀, (f : K) ∈ nonunitsIn R₀ ↔ f ∈ maximalIdeal R₀ := fun f => by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hb.isU_iff]
    exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩
  have hUr : ∀ x : R₀, r x ≠ 0 → IsUnitIn R₀ (x : K) := fun x hx => by
    by_contra hU; exact hx ((hker x).2 ((hmax0 x).1 ⟨x.2, hU⟩))
  let res' : R' →ₐ[vk.integer] ResidueField R' := RegularityOfSemistableCharts.residueAlgHom R'
  have hres' : ∀ x, res' x = residue R' x := RegularityOfSemistableCharts.residueAlgHom_apply R'
  have hres'U : ∀ x : R', IsUnitIn R' (x : K') → res' x ≠ 0 := fun x hx => by
    rw [hres', residue_ne_zero_iff_isUnit, ← hb.isU_iff]; exact hx
  have hres'0 : ∀ x : R', (x : K') ∈ nonunitsIn R' → res' x = 0 := fun x hx => by
    rw [hres', residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hb.isU_iff]; exact hx.2
  have hkerle : RingHom.ker (r : R₀ →+* κ) ≤
      RingHom.ker ((res' : R' →+* ResidueField R').comp (inclusionAlgHom R₀ hle : R₀ →+* R')) := by
    intro a ha
    have ha' : (a : K) ∈ nonunitsIn R₀ := (hmax0 a).2 ((hker a).1 ha)
    refine hres'0 _ ⟨hle a a.2, fun hU => ha'.2 ⟨a.2, fun h0 => hU.2.1 (by show i (a : K) = 0; rw [h0, map_zero]), ?_⟩⟩
    rw [hmem0, map_inv₀]; exact hU.2.2
  let ι : κ →+* ResidueField R' := (r : R₀ →+* κ).liftOfRightInverse (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨_, hkerle⟩
  have hι : ∀ a : R₀, ι (r a) = res' (inclusionAlgHom R₀ hle a) := fun a =>
    RingHom.liftOfRightInverse_comp_apply (r : R₀ →+* κ) _ (Function.rightInverse_surjInv hsurj) ⟨_, hkerle⟩ a
  have hδ' : ∀ j, IsDerivationAlong (res'.comp (inclusionAlgHom R₀ hle)) (fun a => ι (D j a)) := by
    intro j
    refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_⟩
    · simp only [(hP j).add, map_add]
    · simp only [(hP j).leib, map_add, map_mul, hι]; rfl
    · have h1 : algebraMap vk.integer R₀ a = algebraMap k R₀ (a : k) := rfl
      simp only [h1, (hP j).const, map_zero]
  have hδ0 : IsDerivationAlong (res'.comp (inclusionAlgHom R₀ hle)) (fun _ : R₀ => (0 : ResidueField R')) :=
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => by simp, fun _ => rfl⟩
  choose Δ hΔ hΔi hΔμ using fun j : Fin (t + d) =>
    exists_isDerivationAlong_extension_of_transcendental R₀ ht hle hμU.1 hloc res' hres'U (fun a => ι (D j a)) (hδ' j) 0
  obtain ⟨Δ0, hΔ0, hΔ0i, hΔ0μ⟩ := exists_isDerivationAlong_extension_of_transcendental R₀ ht hle hμU.1 hloc res' hres'U (fun _ => 0) hδ0 1
  have hWR' : ∀ j, C.W j ∈ R' := fun j => by
    have := (C.res.1 (MvPolynomial.X j) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X j)).1
    rwa [MvPolynomial.aeval_X] at this
  have hyR' : ∀ l, C.y l ∈ R' := fun l => by
    have : C.y l ∈ nonunitsIn R' := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hcount : t + d + 1 ≤ C.c + C.d := by
    by_contra hlt
    push Not at hlt
    let Δ' : Option (Fin (t + d)) → R' → ResidueField R' := fun o => o.elim Δ0 Δ
    have hΔ' : ∀ o, IsDerivationAlong res' (Δ' o) := fun o => by
      cases o with
      | none => exact hΔ0
      | some j => exact hΔ j
    let vec : Option (Fin (t + d)) → (Fin C.d ⊕ Fin C.c → ResidueField R') :=
      fun o => Sum.elim (fun j => Δ' o ⟨C.W j, hWR' j⟩) (fun l => Δ' o ⟨C.y l, hyR' l⟩)
    have hnot : ¬ LinearIndependent (ResidueField R') vec := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_option] at this
      omega
    obtain ⟨gg, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
    let Λ : R' → ResidueField R' := fun x => ∑ o, gg o * Δ' o x
    have hΛ : IsDerivationAlong res' Λ := by
      refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_⟩
      · simp only [Λ, (hΔ' _).add, mul_add, Finset.sum_add_distrib]
      · simp only [Λ, (hΔ' _).leib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      · simp only [Λ, (hΔ' _).const, mul_zero, Finset.sum_const_zero]
    have hgv : ∀ s, ∑ o, gg o * vec o s = 0 := fun s => by
      have := congrFun hg s
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hΛ0 := eq_zero_of_isDerivationAlong_of_vanish_on_logCoordinates (π := principalIdeal (i g)) C res' hres'0 hres'U Λ hΛ (fun j h => hgv (Sum.inl j)) (fun l h => hgv (Sum.inr l))
      (fun q _ _ hq' _ => absurd (hall _) hq')
    have hnone : gg none = 0 := by
      have h1 := hΛ0 ⟨μ, hμU.1⟩
      simp only [Λ, Fintype.sum_option] at h1
      have h2 : ∑ j, gg (some j) * Δ' (some j) ⟨μ, hμU.1⟩ = 0 :=
        Finset.sum_eq_zero fun j _ => by show gg (some j) * Δ j ⟨μ, hμU.1⟩ = 0; rw [hΔμ, mul_zero]
      rw [h2, add_zero] at h1
      have h3 : Δ' none ⟨μ, hμU.1⟩ = 1 := hΔ0μ
      rwa [h3, mul_one] at h1
    have hsome : ∀ a : R₀, ∑ j, gg (some j) * ι (D j a) = 0 := by
      intro a
      have h1 := hΛ0 (inclusionAlgHom R₀ hle a)
      simp only [Λ, Fintype.sum_option, hnone, zero_mul, zero_add] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by show _ = gg (some j) * Δ j (inclusionAlgHom R₀ hle a); rw [hΔi]
    letI : Algebra κ (ResidueField R') := ι.toAlgebra
    letI : Module.Free κ (ResidueField R') := Module.Free.of_divisionRing (K := κ) (V := ResidueField R')
    letI : Module.Projective κ (ResidueField R') := Module.Projective.of_free
    have hzero : ∀ j, gg (some j) = 0 := by
      intro j
      rw [← Module.forall_dual_apply_eq_zero_iff κ]
      intro φ
      have h1 : ∀ a : R₀, ∑ j, φ (gg (some j)) * D j a = 0 := by
        intro a
        have h2 := congrArg φ (hsome a)
        rw [map_sum, map_zero] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 : gg (some j) * ι (D j a) = D j a • gg (some j) := by
          rw [Algebra.smul_def, mul_comm]; rfl
        rw [h3, map_smul, smul_eq_mul, mul_comm]
      exact congrFun (hind (fun j => φ (gg (some j))) h1) j
    cases j0 with
    | none => exact hj0 hnone
    | some j => exact hj0 (hzero j)
  obtain ⟨n, hn⟩ : ∃ n, C.c + C.d = n + 1 := ⟨C.c + C.d - 1, by omega⟩
  have htr : Algebra.trdeg k K = (n : Cardinal) := by
    refine HomogeneousLogCoordinates.eq_natCast_of_add_one_eq_natCast_succ ?_
    rw [← HomogeneousLogCoordinates.trdeg_eq_trdeg_add_one_of_transcendental ht htop, C.dim, hr0, zero_add, hn]
  let valk : R₀ →ₐ[k] K := { R₀.val.toRingHom with commutes' := fun _ => rfl }
  have hval : ∀ {σ : Type} (v : σ → R₀) (q : MvPolynomial σ k),
      ((MvPolynomial.aeval v q : R₀) : K) = MvPolynomial.aeval (fun s => (v s : K)) q := by
    intro σ v q
    show valk (MvPolynomial.aeval v q) = _
    rw [MvPolynomial.comp_aeval_apply]; rfl
  have hne : ∀ {σ : Type} (q : MvPolynomial σ k), q ≠ 0 → ∃ m, q.coeff m ∉ (⊥ : Ideal k) := by
    intro σ q hq
    by_contra hcon
    exact hq (MvPolynomial.ext _ _ fun m => by
      rw [MvPolynomial.coeff_zero_apply]; by_contra h; exact hcon ⟨m, fun h' => h ((Ideal.mem_bot).1 h')⟩)
  have helim : ∀ f : R₀, (fun o : Option (Fin d) => Option.elim o (f : K) fun j => (w j : K)) =
      fun o => ((Option.elim o f w : R₀) : K) := fun f => by
    funext o; cases o <;> rfl
  have hsep0 : ∀ f ∈ R₀, ∃ q : MvPolynomial (Option (Fin d)) k, IsPrimitive vk q ∧
      MvPolynomial.aeval (fun o => Option.elim o f fun j => (w j : K)) q ∈ nonunitsIn R₀ ∧
      IsUnitIn R₀ (MvPolynomial.aeval (fun o => Option.elim o f fun j => (w j : K)) (MvPolynomial.pderiv none q)) := by
    intro f hf
    obtain ⟨q, -, hq0, hq1⟩ := hii ⟨f, hf⟩
    have hqne : q ≠ 0 := fun h => hq1 (by rw [h, map_zero, map_zero, map_zero])
    obtain ⟨a, ha0, hprim⟩ := DimensionAtPoints.exists_C_mul_isPrimitive (vk := vk) q hqne
    have hra : r (algebraMap k R₀ a) ≠ 0 := by
      rw [AlgHom.commutes]; exact (_root_.map_ne_zero _).2 ha0
    refine ⟨MvPolynomial.C a * q, hprim, ?_, ?_⟩
    · rw [helim ⟨f, hf⟩, ← hval]
      refine (hmax0 _).2 ((hker _).1 ?_)
      rw [map_mul, map_mul, hq0, mul_zero]
    · rw [MvPolynomial.pderiv_C_mul, helim ⟨f, hf⟩, ← hval]
      refine hUr _ ?_
      rw [map_mul, map_mul, MvPolynomial.aeval_C]
      exact mul_ne_zero hra hq1
  let y' : Fin (n - d) → K := fun j => if h : (j : ℕ) < t then (y ⟨j, h⟩ : K) else 0
  have hmaxl : nonunitsIn R₀ = span R₀ (Set.range y') := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxm : (⟨x, hx.1⟩ : R₀) ∈ Ideal.span (∅ ∪ Set.range y) := by rw [hy]; exact (hmax0 _).mp hx
      change (⟨x, hx.1⟩ : R₀) ∈ Submodule.span R₀ (∅ ∪ Set.range y) at hxm
      suffices h : ∀ u ∈ Submodule.span R₀ (∅ ∪ Set.range y), (u : K) ∈ span R₀ (Set.range y') from h _ hxm
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        rcases hu with hu | ⟨j, rfl⟩
        · exact absurd hu (Set.notMem_empty _)
        · refine Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩
          simp [y', j.2]
      | zero => exact Submodule.zero_mem _
      | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
      | smul a u _ hu => exact Submodule.smul_mem _ a hu
    · have hsub' : Set.range y' ⊆ nonunitsIn R₀ := by
        rintro f ⟨j, rfl⟩
        simp only [y']
        split_ifs with h
        · refine (hmax0 _).mpr ?_
          rw [← hy]; exact Ideal.subset_span (Or.inr ⟨_, rfl⟩)
        · exact ⟨zero_mem R₀, fun h => h.2.1 rfl⟩
      calc span R₀ (Set.range y') ⊆ span R₀ (nonunitsIn R₀) := Submodule.span_mono hsub'
        _ = nonunitsIn R₀ := hb.nonU_add hloc0
  have hall0 : ∀ q : k × (Fin 0 → ℤ), q ∈ polytopeMonoid vk (fun s : Fin 0 => s.elim0) := fun q s => s.elim0
  exact ⟨{ r := 0, c := n - d, d := d, m := 0
           e := fun j => j.elim0
           t := fun s => s.elim0
           y := y'
           W := fun j => (w j : K)
           hor := fun _ => ⟨rfl, hkR₀⟩
           sharp := fun q _ _ _ => Subsingleton.elim _ _
           maxl := by
             rw [hmaxl]
             congr 1
             ext x
             exact ⟨fun h => Or.inr h, fun h => h.elim (fun ⟨q, _, _, hq, _⟩ => absurd (hall0 _) hq) id⟩
           res := ⟨fun p hp => by
               rw [← hval]
               exact hUr _ (hi p (hne p (DimensionAtPoints.ne_zero_of_isPrimitive hp))), fun f hf => by
               obtain ⟨q, hq, h1, -⟩ := hsep0 f hf
               exact ⟨q, hq, h1⟩⟩
           sep := fun f hf => by
             obtain ⟨q, hq, h1, h2⟩ := hsep0 f hf
             exact ⟨q, hq.1, h1, h2⟩
           dim := by
             rw [htr]
             congr 1
             omega
           bdry := ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, hϖ0, hϖ1, by
             rw [radical_eq_of_isUnitIn_mem_span (S := {algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)}) (hcU0 _ hϖ0)
                 (Submodule.subset_span (Set.mem_singleton _)),
               radical_eq_of_isUnitIn_mem_span (S := principalIdeal g R₀) hgU0
                 (Submodule.subset_span (Submodule.subset_span (Set.mem_singleton _) : g ∈ principalIdeal g R₀))]⟩ }⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
