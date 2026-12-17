import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.HorizontalEtaleLevelChartDefs
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.SemistableChartCover
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.ChartSpecDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LyingOver
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

private theorem radical_eq_univ_of_unit_mem_span {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]
    (S : Subalgebra vk.integer K) (T : Set K) {u : K} (hu : u ∈ span S T) (h0 : u ≠ 0) (hi : u⁻¹ ∈ S) :
    radical S T = {f | f ∈ S} := by
  ext f
  refine ⟨fun h => h.1, fun hf => ⟨hf, 1, ?_⟩⟩
  rw [pow_one]
  have h1 := Submodule.smul_mem (Submodule.span S T) (⟨f * u⁻¹, S.mul_mem hf hi⟩ : S) (show u ∈ Submodule.span S T from hu)
  rw [Subalgebra.smul_def, smul_eq_mul] at h1
  have e : f * u⁻¹ * u = f := by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
  rw [show ((⟨f * u⁻¹, S.mul_mem hf hi⟩ : S) : K) = f * u⁻¹ from rfl, e] at h1
  exact h1

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem algebraMap_valuedField_mem_of_isUnitIn_uniformizer {R : Subalgebra g.vE.integer K} (hπ : IsUnitIn R (algebraMap g.Eb K g.π)) (c : g.Eb) :
    algebraMap g.Eb K c ∈ R := by
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_uniformizer_pow_mul_algebraMap_mem (vk := g.vE) R c
  have hN' : algebraMap g.Eb K g.π ^ N * algebraMap g.Eb K c ∈ R := hN
  have e : algebraMap g.Eb K c = (algebraMap g.Eb K g.π)⁻¹ ^ N * (algebraMap g.Eb K g.π ^ N * algebraMap g.Eb K c) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ.2.1, one_pow, one_mul]
  rw [e]
  exact R.mul_mem (R.pow_mem hπ.2.2 N) hN'

end

private theorem injective_of_etale_of_isDomain {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    (hφ : φ.Etale) : Function.Injective φ := by
  letI : Algebra R S := φ.toAlgebra
  have : Algebra.Etale R S := hφ
  have : Module.Flat R S := inferInstance
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) (mem_nonZeroDivisors_of_ne_zero hp0)
  apply one_ne_zero (α := S)
  apply hreg
  show p • (1 : S) = p • (0 : S)
  rw [smul_zero, Algebra.smul_def, mul_one]
  exact hp

private theorem inv_uniformizerForm_mem_and_away_equiv_localization {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (C : Subalgebra L.valuation.integer L.FormField) (Bs : Subalgebra L.E L.FormField) (hAB : ∀ x ∈ C, x ∈ Bs)
    (hden : ∀ b ∈ Bs, ∃ M : ℕ, L.uniformizerForm ^ M * b ∈ C) (hpiA : L.uniformizerForm ∈ C) (f : Bs) (hf0 : (f : L.FormField) ≠ 0) (N : ℕ)
    (hN : L.uniformizerForm ^ N * (f : L.FormField) ∈ C) :
    L.uniformizerForm⁻¹ ∈ away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField)) ∧
    ∃ χ : Localization.Away f →+* away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField)), Function.Bijective χ ∧
      ∀ b : Bs, (χ (algebraMap Bs (Localization.Away f) b) : L.FormField) = b := by
  have hpi0 : L.uniformizerForm ≠ 0 := fun h =>
    L.ne (congrArg Subtype.val ((map_eq_zero_iff _ (algebraMap L.E L.FormField).injective).1 h))
  have hs : L.uniformizerForm ^ (N + 1) * (f : L.FormField) ∈ C := by
    rw [show L.uniformizerForm ^ (N + 1) * (f : L.FormField) = L.uniformizerForm * (L.uniformizerForm ^ N * f) by ring]
    exact C.mul_mem hpiA hN
  have hs0 : L.uniformizerForm ^ (N + 1) * (f : L.FormField) ≠ 0 := mul_ne_zero (pow_ne_zero _ hpi0) hf0
  set s : L.FormField := L.uniformizerForm ^ (N + 1) * (f : L.FormField) with hsdef
  set As' := away C s with hAs'
  have hu : IsUnit (algebraMap Bs L.FormField f) := isUnit_iff_ne_zero.2 hf0
  let j : Localization.Away f →+* L.FormField := IsLocalization.Away.lift f hu
  have hj1 : ∀ b : Bs, j (algebraMap Bs (Localization.Away f) b) = (b : L.FormField) := fun b =>
    IsLocalization.Away.lift_eq f hu b
  have hj2 : ∀ z : Localization.Away f, ∃ (b : Bs) (k : ℕ), j z * (f : L.FormField) ^ k = b := by
    intro z
    obtain ⟨⟨b, m⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
    obtain ⟨k, hk⟩ := m.2
    refine ⟨b, k, ?_⟩
    have := congrArg j hz
    rw [map_mul, hj1, hj1] at this
    rw [← this, ← hk]
    simp
  have hjinj : Function.Injective j := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨b, m⟩, hzb⟩ := IsLocalization.surj (Submonoid.powers f) z
    have h1 := congrArg j hzb
    rw [map_mul, hj1, hj1, hz, zero_mul] at h1
    have hb : b = 0 := Subtype.ext h1.symm
    rw [hb, map_zero] at hzb
    exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units (Localization.Away f) m)).1 hzb
  have hpinv : L.uniformizerForm⁻¹ ∈ As' := by
    have e : L.uniformizerForm⁻¹ = (L.uniformizerForm ^ N * f) * s⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hs0]
      calc L.uniformizerForm⁻¹ * (L.uniformizerForm ^ (N + 1) * f) = (L.uniformizerForm⁻¹ * L.uniformizerForm) * (L.uniformizerForm ^ N * f) := by ring
        _ = L.uniformizerForm ^ N * f := by rw [inv_mul_cancel₀ hpi0, one_mul]
    rw [e]
    exact As'.mul_mem (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.le_away _ _ hN) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.inv_mem_away _ _)
  have hi1 : ∀ z, j z ∈ As' := by
    intro z
    obtain ⟨b, k, hz⟩ := hj2 z
    obtain ⟨M, hM⟩ := hden b b.2
    rw [hAs', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_away hs hs0]
    refine ⟨k + M, ?_⟩
    have e : s ^ (k + M) * j z = (L.uniformizerForm ^ (N + 1)) ^ k * (L.uniformizerForm ^ N * f) ^ M * (L.uniformizerForm ^ M * b) := by
      rw [hsdef]
      linear_combination ((L.uniformizerForm ^ (N + 1)) ^ (k + M) * (f : L.FormField) ^ M) * hz
    rw [e]
    exact C.mul_mem (C.mul_mem (C.pow_mem (C.pow_mem hpiA _) _)
      (C.pow_mem hN _)) hM
  have hi2 : ∀ x ∈ As', ∃ z, j z = x := by
    intro x hx
    rw [hAs', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.mem_away hs hs0] at hx
    obtain ⟨m, hm⟩ := hx
    have hc : (L.uniformizerForm⁻¹ ^ (N + 1)) ^ m ∈ Bs := by
      have e : L.uniformizerForm⁻¹ = algebraMap L.E L.FormField L.subfieldUniformizer⁻¹ := by rw [map_inv₀]; rfl
      rw [e, ← map_pow, ← map_pow]
      exact Bs.algebraMap_mem _
    let b : Bs := ⟨s ^ m * x * (L.uniformizerForm⁻¹ ^ (N + 1)) ^ m, Bs.mul_mem (hAB _ hm) hc⟩
    refine ⟨IsLocalization.mk' (Localization.Away f) b (⟨f ^ m, m, rfl⟩ : Submonoid.powers f), ?_⟩
    have h1 := congrArg j (IsLocalization.mk'_spec (Localization.Away f) b (⟨f ^ m, m, rfl⟩ : Submonoid.powers f))
    rw [map_mul, hj1, hj1] at h1
    have hfm : ((f ^ m : Bs) : L.FormField) ≠ 0 := by rw [SubmonoidClass.coe_pow]; exact pow_ne_zero _ hf0
    have hq : (L.uniformizerForm ^ (N + 1)) ^ m * (L.uniformizerForm⁻¹ ^ (N + 1)) ^ m = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hpi0, one_pow, one_pow]
    apply mul_right_cancel₀ hfm
    rw [h1]
    show s ^ m * x * (L.uniformizerForm⁻¹ ^ (N + 1)) ^ m = x * _
    rw [SubmonoidClass.coe_pow, hsdef]
    linear_combination (x * (f : L.FormField) ^ m) * hq
  refine ⟨hpinv, j.codRestrict As' hi1, ⟨fun a b h => hjinj (congrArg Subtype.val h), fun x => ?_⟩, hj1⟩
  obtain ⟨z, hz⟩ := hi2 x.1 x.2
  exact ⟨z, Subtype.ext hz⟩

private theorem isGenericFiberChartAt_away_uniformizerForm_pow_mul {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (C : Subalgebra L.valuation.integer L.FormField) (Bs : Subalgebra L.E L.FormField) (hAB : ∀ x ∈ C, x ∈ Bs)
    (hden : ∀ b ∈ Bs, ∃ M : ℕ, L.uniformizerForm ^ M * b ∈ C) (hpiA : L.uniformizerForm ∈ C) (f : Bs) (hf0 : (f : L.FormField) ≠ 0) (N : ℕ)
    (hN : L.uniformizerForm ^ N * (f : L.FormField) ∈ C) (n : ℕ) (φ : MvPolynomial (Fin n) L.E →ₐ[L.E] Localization.Away f)
    (hφ : φ.toRingHom.Etale) (hchs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField)))) :
    IsGenericFiberChartAt L (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField))) := by
  have hpi0 : L.uniformizerForm ≠ 0 := fun h =>
    L.ne (congrArg Subtype.val ((map_eq_zero_iff _ (algebraMap L.E L.FormField).injective).1 h))
  obtain ⟨hpinv, χ, hχ, hχ1⟩ := inv_uniformizerForm_mem_and_away_equiv_localization L C Bs hAB hden hpiA f hf0 N hN
  have hnt : (1 : Localization.Away f) ≠ 0 := fun h => one_ne_zero (α := L.FormField) (by
    have := congrArg (fun z => ((χ z : (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField)))) : L.FormField)) h
    simpa using this)
  let ρ : MvPolynomial (Fin n ⊕ Fin 0) L.E ≃ₐ[L.E] MvPolynomial (Fin n) L.E :=
    MvPolynomial.renameEquiv L.E (Equiv.sumEmpty (Fin n) (Fin 0))
  let Θ : MvPolynomial (Fin n ⊕ Fin 0) L.E →+* (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField))) := χ.comp (φ.toRingHom.comp ρ.toRingEquiv.toRingHom)
  have hΘ : Θ.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ρ.toRingEquiv.bijective) hφ)
    (RingHom.Etale.of_bijective hχ)
  have : Nontrivial (Localization.Away f) := ⟨⟨1, 0, hnt⟩⟩
  have hφinj : Function.Injective φ := injective_of_etale_of_isDomain φ.toRingHom hφ
  have hΘinj : Function.Injective Θ := hχ.1.comp (hφinj.comp ρ.injective)
  let y : Fin n → L.FormField := fun i => (χ (φ (MvPolynomial.X i)) : L.FormField)
  let W : Fin 0 → L.FormField := fun i => i.elim0
  have hΘY : ∀ p, (Θ p : L.FormField) = MvPolynomial.aeval (Sum.elim y W) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      show (χ (φ (ρ (MvPolynomial.C a))) : L.FormField) = _
      rw [MvPolynomial.aeval_C]
      have e1 : ρ (MvPolynomial.C a) = MvPolynomial.C a := by
        simp [ρ, MvPolynomial.renameEquiv_apply]
      rw [e1, ← MvPolynomial.algebraMap_eq, φ.commutes,
        IsScalarTower.algebraMap_apply L.E Bs (Localization.Away f), hχ1]
      simp
    | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Subalgebra.coe_mul, hp, MvPolynomial.aeval_X]
      congr 1
      rcases i with i | i
      · show (χ (φ (ρ (MvPolynomial.X (Sum.inl i)))) : L.FormField) = _
        have e1 : ρ (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := by
          simp [ρ, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        rw [e1]
        rfl
      · exact i.elim0
  have hYinj : Function.Injective (MvPolynomial.aeval (R := L.E) (Sum.elim y W)) := fun p q h =>
    hΘinj (Subtype.ext (by rw [hΘY, hΘY]; exact h))
  let P := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := L.valuation) (r := 0) (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) Set.univ y W
  have hk : ∀ a : L.E, algebraMap L.E L.FormField a ∈ P := fun a =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a, fun i => i.elim0), trivial, by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩))
  have hx : ∀ i, Sum.elim y W i ∈ P := by
    rintro (i | i)
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact i.elim0
  have hmem : ∀ p, MvPolynomial.aeval (R := L.E) (Sum.elim y W) p ∈ P := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact hk a
    | add p q hp hq => rw [map_add]; exact P.add_mem hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact P.mul_mem hp (hx i)
  have hsurj : ∀ z ∈ P, ∃ p, MvPolynomial.aeval (R := L.E) (Sum.elim y W) p = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨MvPolynomial.C q.1, by rw [MvPolynomial.aeval_C]; simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]⟩
      · exact ⟨MvPolynomial.X (Sum.inl i), MvPolynomial.aeval_X _ _⟩
      · exact i.elim0
    | algebraMap a => exact ⟨MvPolynomial.C (a : L.E), MvPolynomial.aeval_C _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, map_mul _ _ _⟩
  have hPA : P ≤ (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField))) := fun z hz => by
    obtain ⟨p, rfl⟩ := hsurj z hz
    rw [← hΘY p]
    exact (Θ p).2
  let ψP : MvPolynomial (Fin n ⊕ Fin 0) L.E →+* P :=
    (MvPolynomial.aeval (R := L.E) (Sum.elim y W)).toRingHom.codRestrict P hmem
  have hψP : Function.Bijective ψP := ⟨fun a b h => hYinj (congrArg Subtype.val h), fun z => by
    obtain ⟨p, hp⟩ := hsurj z.1 z.2
    exact ⟨p, Subtype.ext hp⟩⟩
  let eP := RingEquiv.ofBijective ψP hψP
  have hinc : (Subalgebra.inclusion hPA).toRingHom = Θ.comp eP.symm.toRingHom := by
    refine RingHom.ext fun z => Subtype.ext ?_
    show (z : L.FormField) = (Θ (eP.symm z) : L.FormField)
    rw [hΘY]
    exact (congrArg Subtype.val (eP.apply_symm_apply z)).symm
  have hli : LinearIndependent L.E (fun m : (Fin n ⊕ Fin 0) →₀ ℕ => m.prod fun i k => Sum.elim y W i ^ k) := by
    have h := (MvPolynomial.basisMonomials (Fin n ⊕ Fin 0) L.E).linearIndependent.map'
      (MvPolynomial.aeval (R := L.E) (Sum.elim y W)).toLinearMap (LinearMap.ker_eq_bot.2 hYinj)
    have e : (⇑(MvPolynomial.aeval (R := L.E) (Sum.elim y W)).toLinearMap ∘ ⇑(MvPolynomial.basisMonomials (Fin n ⊕ Fin 0) L.E)) =
        fun m : (Fin n ⊕ Fin 0) →₀ ℕ => m.prod fun i k => Sum.elim y W i ^ k := by
      funext m
      simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
    rw [e] at h
    exact h
  have hind : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) (r := 0) (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) (Set.univ : Set (L.E × (Fin 0 → ℤ))) y W := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
    have e2 : (fun t : (Fin 0 → ℤ) × ((Fin n ⊕ Fin 0) →₀ ℕ) =>
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) t.1 * t.2.prod fun i k => Sum.elim y W i ^ k) =
        (fun m : (Fin n ⊕ Fin 0) →₀ ℕ => m.prod fun i k => Sum.elim y W i ^ k) ∘ Prod.snd := by
      funext t
      simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
    rw [e2]
    exact hli.comp Prod.snd (fun a b h => Prod.ext (Subsingleton.elim _ _) h)
  refine ⟨n, 0, y, W, hchs, ⟨0, fun i => i.elim0, fun _ => rfl, ?_⟩, ⟨hPA, ?_⟩, hind, Set.mem_univ _, one_ne_zero,
    fun _ _ _ => ⟨0, Set.mem_univ _⟩, ?_⟩
  · ext q
    simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid]
  · show RingHom.Etale (Subalgebra.inclusion hPA).toRingHom
    rw [hinc]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eP.symm.bijective) hΘ
  · intro S hS
    have hAS : (away C (L.uniformizerForm ^ (N + 1) * (f : L.FormField))) ≤ S := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hS
    have h1 : L.uniformizerForm ∈ span S (L.uniformizerIdeal S) :=
      Submodule.subset_span (show L.uniformizerForm ∈ L.uniformizerIdeal S from Submodule.subset_span (Set.mem_singleton _))
    have h2 : (1 : L.FormField) ∈ span S {monomialTerm (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) ((1 : L.E), (0 : Fin 0 → ℤ))} := by
      have e : monomialTerm (fun i => i.elim0 : Fin 0 → L.FormFieldˣ) ((1 : L.E), (0 : Fin 0 → ℤ)) = 1 := by simp [monomialTerm]
      rw [e]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact (radical_eq_univ_of_unit_mem_span S _ h1 hpi0 (hAS hpinv)).trans
      (radical_eq_univ_of_unit_mem_span S _ h2 one_ne_zero (by rw [inv_one]; exact S.one_mem)).symm

theorem etaleLevelChartOfSmooth_of_smoothLocallyEtale (hS : SmoothLocallyEtaleOverAffineSpace.{u}) : EtaleLevelChartOfSmooth.{u} := by
  intro kk _ g K _ _ L A hF hA hL hsm R hR hV
  generalize hBs : Algebra.adjoin L.E (L.restrictSubalgebra A : Set L.FormField) = Bs at hsm
  have hπR : IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hV ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.algebraMap_uniformizer_mem (vk := g.vE) R, h⟩
  have hpi0 : L.uniformizerForm ≠ 0 := fun h =>
    L.ne (congrArg Subtype.val ((map_eq_zero_iff _ (algebraMap L.E L.FormField).injective).1 h))
  have hpiR : IsUnitIn R (L.incl L.uniformizerForm) := by
    have e : L.incl L.uniformizerForm = algebraMap g.Eb K (L.subfieldUniformizer : g.Eb) := L.compat L.subfieldUniformizer
    refine ⟨?_, (map_ne_zero L.incl).2 hpi0, ?_⟩
    · rw [e]; exact algebraMap_valuedField_mem_of_isUnitIn_uniformizer hπR _
    · rw [e, ← map_inv₀]; exact algebraMap_valuedField_mem_of_isUnitIn_uniformizer hπR _
  have hAR : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
  have hpiA : L.uniformizerForm ∈ L.restrictSubalgebra A := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.algebraMap_uniformizer_mem (vk := L.valuation) (L.restrictSubalgebra A)
  have hAB : ∀ x ∈ L.restrictSubalgebra A, x ∈ Bs := fun x hx => hBs ▸ Algebra.subset_adjoin hx
  have hden : ∀ b ∈ Bs, ∃ M : ℕ, L.uniformizerForm ^ M * b ∈ L.restrictSubalgebra A := by
    intro b hb
    rw [← hBs] at hb
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_uniformizer_pow_mul_mem_of_mem_adjoin (vk := L.valuation) (A := L.restrictSubalgebra A) (fun x hx => hx) hb
  have hBR : ∀ b ∈ Bs, L.incl b ∈ R := by
    intro b hb
    obtain ⟨M, hM⟩ := hden b hb
    have h1 : L.incl (L.uniformizerForm ^ M * b) ∈ R := hAR hM
    rw [map_mul, map_pow] at h1
    have e : L.incl b = (L.incl L.uniformizerForm)⁻¹ ^ M * (L.incl L.uniformizerForm ^ M * L.incl b) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpiR.2.1, one_pow, one_mul]
    rw [e]
    exact R.mul_mem (R.pow_mem hpiR.2.2 M) h1
  obtain ⟨hloc, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have : IsLocalRing R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc
  let ψ : Bs →+* R :=
    { toFun := fun b => ⟨L.incl b, hBR b b.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have : ((IsLocalRing.maximalIdeal R).comap ψ).IsPrime := Ideal.comap_isPrime ψ _
  obtain ⟨f, n, φ, hf, hφ⟩ := hS L.E Bs ((IsLocalRing.maximalIdeal R).comap ψ)
  have hfu : IsUnit (ψ f) := by
    by_contra h
    exact hf (Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 h))
  have hfR : IsUnitIn R (L.incl f) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff (ψ f)).2 hfu
  have hf0 : (f : L.FormField) ≠ 0 := fun h => hfR.2.1 (by rw [h, map_zero])
  obtain ⟨N, hN⟩ := hden f f.2
  have hs : L.uniformizerForm ^ (N + 1) * (f : L.FormField) ∈ L.restrictSubalgebra A := by
    rw [show L.uniformizerForm ^ (N + 1) * (f : L.FormField) = L.uniformizerForm * (L.uniformizerForm ^ N * f) by ring]
    exact (L.restrictSubalgebra A).mul_mem hpiA hN
  have hs0 : L.uniformizerForm ^ (N + 1) * (f : L.FormField) ≠ 0 := mul_ne_zero (pow_ne_zero _ hpi0) hf0
  have hsA : L.incl (L.uniformizerForm ^ (N + 1) * (f : L.FormField)) ∈ A := hs
  have hsne : L.incl (L.uniformizerForm ^ (N + 1) * (f : L.FormField)) ≠ 0 := (map_ne_zero L.incl).2 hs0
  obtain ⟨hch', hsp'⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isAffineChart_away hA hsA hsne
  have hlev' := isChartDefinedOverForm_away L A hL (L.uniformizerForm ^ (N + 1) * (f : L.FormField))
  have hdn := restrictSubalgebra_away_inclusion L A hs hs0
  have hchs := ((chartSpecDescends_of_adjoin_of_localization FormsOverSubfield.adjoinHasFormOverSubfield FormsOverSubfield.formOfLocalizationEqOverSubfield FormsOverSubfield.existsPrimeLyingOverOverSubfield) kk g g.E₀ K L _ hch' hlev').1
  refine ⟨_, hch', hlev', ?_, ?_, ?_⟩
  · rw [hsp']
    refine ⟨hR, ?_⟩
    rw [map_mul, map_pow]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.isUnitIn_pow hpiR _) hfR
  · rw [hsp']
    exact fun R' h => h.1
  rw [hdn] at hchs ⊢
  exact isGenericFiberChartAt_away_uniformizerForm_pow_mul L _ Bs hAB hden hpiA f hf0 N hN n φ hφ hchs

end Desingularization.SemistableReduction.LevelIdeals
