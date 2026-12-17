import LargeCharacteristic.LocalInvariant.AdmissibleTangent
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.LocalInvariant.AdmissibleParametersExists

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

open scoped TensorProduct

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleParameters_isTorsionFreeVia (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) : IsTorsionFreeVia D φ := by
  classical
  have := hD.isNoetherianRing
  obtain ⟨n, φ₀, hφ₀, htf₀⟩ := hD.exists_projection
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let ren : MvPowerSeries (Fin (Fintype.card σ)) (ResidueField D) ≃ₐ[ResidueField D]
      MvPowerSeries σ (ResidueField D) := MvPowerSeries.renameEquiv _ e.symm
  let φ' := φ.comp ren.toRingHom
  have hφ' : IsProjection D φ' := by
    refine ⟨hφ.injective.comp ren.injective, ⟨fun a ha => ?_⟩, fun c => ?_, ?_⟩
    · have h1 : IsUnit (ren a) := hφ.isLocalHom.map_nonunit (ren a) ha
      have h2 := h1.map ren.symm.toRingHom
      simpa using h2
    · show residue D (φ (ren (MvPowerSeries.C c))) = c
      have : ren (MvPowerSeries.C c) = MvPowerSeries.C c := by
        have := ren.commutes c
        simpa [MvPowerSeries.algebraMap_apply] using this
      rw [this]
      exact hφ.residue_apply_C c
    · exact hφ.finite.comp (RingHom.Finite.of_surjective _ ren.surjective)
  have htf' := unmixed_isTorsionFreeVia hφ₀ htf₀ hφ'
  intro v d h
  have h1 : φ' (ren.symm v) * d = 0 := by
    show φ (ren (ren.symm v)) * d = 0
    rw [AlgEquiv.apply_symm_apply]
    exact h
  rcases htf' _ d h1 with h2 | h2
  · left
    have := congrArg ren h2
    simpa using this
  · exact Or.inr h2

theorem admissibleParameters_ringKrullDim {τ : Type*} [Fintype τ]
    {ψ : MvPowerSeries τ (ResidueField D) →+* D} (hψ : IsProjection D ψ) :
    ringKrullDim D = Fintype.card τ := by
  let _ := ψ.toAlgebra
  have : Module.Finite (MvPowerSeries τ (ResidueField D)) D := hψ.finite
  have : Algebra.IsIntegral (MvPowerSeries τ (ResidueField D)) D :=
    Algebra.IsIntegral.of_finite _ _
  rw [← ringKrullDim_eq_of_isIntegral (A := MvPowerSeries τ (ResidueField D)) (B := D)
    hψ.injective, ringKrullDim_mvPowerSeries]

theorem admissibleParameters_card_eq (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) :
    Fintype.card σ = F.n := by
  have _ := hD
  have h1 := admissibleParameters_ringKrullDim hφ
  have h2 := admissibleParameters_ringKrullDim F.isProjection
  rw [h1, Fintype.card_fin] at h2
  exact_mod_cast h2

theorem admissibleParameters_eval₂_charpoly (hD : IsClassDD D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsProjection D φ) (x : D)
    {P : Polynomial (MvPowerSeries σ (ResidueField D))}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField D)))) =
      projectionCharpoly D φ x) :
    P.eval₂ φ x = 0 := by
  classical
  set A := MvPowerSeries σ (ResidueField D)
  have : IsDomain A := NoZeroDivisors.to_isDomain _
  let _ := φ.toAlgebra
  have hfin : Module.Finite A D := hφ.finite
  have hcp : projectionCharpoly D φ x = genericCharpoly A D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have htf := admissibleParameters_isTorsionFreeVia hD hφ
  let f : D →ₗ[A] FractionRing A ⊗[A] D := TensorProduct.mk A (FractionRing A) D 1
  have hloc : IsLocalizedModule (nonZeroDivisors A) f :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) (FractionRing A) f).mpr
      (TensorProduct.isBaseChange A D (FractionRing A))
  have himg : f (P.eval₂ φ x) = 0 := by
    have h1 : f (P.eval₂ φ x) = Algebra.TensorProduct.includeRight (R := A) (A := FractionRing A)
        (Polynomial.aeval x P) := by
      rw [Polynomial.aeval_def]
      rfl
    rw [h1, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap (FractionRing A), hP,
      hcp]
    exact aeval_genericCharpoly x
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) f).mp himg
  rw [Submonoid.smul_def, Algebra.smul_def] at hs
  rcases htf s (P.eval₂ φ x) hs with h | h
  · exact absurd h (nonZeroDivisors.ne_zero s.2)
  · exact h

section Span

theorem admissibleParameters_eq_sum_X {n : ℕ} {κ : Type*} [Field κ]
    {h : MvPowerSeries (Fin n) κ} (hh : MvPowerSeries.constantCoeff h = 0) :
    ∃ g : Fin n → MvPowerSeries (Fin n) κ, h = ∑ j, MvPowerSeries.X j * g j := by
  classical
  let first : (Fin n →₀ ℕ) → Option (Fin n) := fun ν =>
    if hν : ν.support.Nonempty then some (ν.support.min' hν) else none
  let g : Fin n → MvPowerSeries (Fin n) κ := fun j μ =>
    if first (μ + Finsupp.single j 1) = some j then
      MvPowerSeries.coeff (μ + Finsupp.single j 1) h else 0
  refine ⟨g, ?_⟩
  ext ν
  rw [map_sum]
  have hterm : ∀ j, MvPowerSeries.coeff ν (MvPowerSeries.X j * g j) =
      if Finsupp.single j 1 ≤ ν ∧ first ν = some j then MvPowerSeries.coeff ν h else 0 := by
    intro j
    rw [mul_comm, show (MvPowerSeries.X j : MvPowerSeries (Fin n) κ) =
      MvPowerSeries.monomial (Finsupp.single j 1) 1 from rfl, MvPowerSeries.coeff_mul_monomial,
      mul_one]
    by_cases hle : Finsupp.single j 1 ≤ ν
    · rw [if_pos hle]
      show (if first (ν - Finsupp.single j 1 + Finsupp.single j 1) = some j then
        MvPowerSeries.coeff (ν - Finsupp.single j 1 + Finsupp.single j 1) h else 0) = _
      rw [tsub_add_cancel_of_le hle]
      by_cases hf : first ν = some j
      · rw [if_pos hf, if_pos ⟨hle, hf⟩]
      · rw [if_neg hf, if_neg (fun h' => hf h'.2)]
    · rw [if_neg hle, if_neg (fun h' => hle h'.1)]
  simp only [hterm]
  by_cases hν : ν.support.Nonempty
  · set j₀ := ν.support.min' hν
    have hfirst : first ν = some j₀ := by simp only [first, dif_pos hν]; rfl
    have hle : Finsupp.single j₀ 1 ≤ ν := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hν))
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos ⟨hle, hfirst⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨-, h'⟩
      rw [hfirst] at h'
      exact hj (Option.some_injective _ h').symm
    · intro h'
      exact absurd (Finset.mem_univ j₀) h'
  · have hν0 : ν = 0 := by
      rw [Finsupp.support_nonempty_iff, not_not] at hν
      exact hν
    have hfirst : first ν = none := by simp only [first, dif_neg hν]
    rw [Finset.sum_eq_zero fun j _ => if_neg (by rintro ⟨-, h'⟩; rw [hfirst] at h'; cases h')]
    rw [hν0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh]

theorem admissibleParameters_constantCoeff_of_mem_ideal {n : ℕ} {κ : Type*} [Field κ]
    (C : Centre (Fin n) κ) (hC : C.Y = MvPowerSeries.X) {l : ℕ} (hl : 1 ≤ l)
    {g : MvPowerSeries (Fin n) κ} (hg : g ∈ C.ideal l) :
    MvPowerSeries.constantCoeff g = 0 := by
  have hφ : ∀ s, (AlgEquiv.refl : MvPowerSeries (Fin n) κ ≃ₐ[κ] _) (C.Y s) =
      MvPowerSeries.X s := fun s => by rw [hC]; rfl
  rw [C.mem_ideal_iff hφ] at hg
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_contra hne
  have h1 := hg 0 hne
  rw [exponentWeight_zero] at h1
  have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  linarith

theorem admissibleParameters_map_mem {σ : Type*} {φ : MvPowerSeries σ (ResidueField D) →+* D}
    (hφ : IsProjection D φ) {g : MvPowerSeries σ (ResidueField D)}
    (hg : MvPowerSeries.constantCoeff g = 0) : φ g ∈ maximalIdeal D := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hφ.isLocalHom.map_nonunit g hu
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hg] at this
  exact not_isUnit_zero this

theorem admissibleParameters_x_mem (hD : IsClassDD D) (F : WeightedProjection D) (i : Fin F.m) :
    F.x i ∈ maximalIdeal D := by
  classical
  set f := F.system.f i with hfdef
  have hev := admissibleParameters_eval₂_charpoly hD F.isProjection (F.x i)
    (F.isCharacteristicSystem.map_eq i)
  have hadm := F.admissible.2 i
  have hdeg : f.natDegree = F.system.deg := F.system.natDegree_eq i
  have hmon : f.Monic := F.system.monic i
  have hcoeff : ∀ n < F.system.deg, F.φ (f.coeff n) ∈ maximalIdeal D := by
    intro n hn
    have h1 := hadm (F.system.deg - n) (by omega) (by omega)
    rw [Pi.zero_apply, Polynomial.taylor_zero, Nat.sub_sub_self hn.le] at h1
    exact admissibleParameters_map_mem F.isProjection
      (admissibleParameters_constantCoeff_of_mem_ideal _ rfl (l := F.system.deg - n) (by omega) h1)
  have hpow : F.x i ^ F.system.deg ∈ maximalIdeal D := by
    rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
      hmon.coeff_natDegree, map_one, one_mul, hdeg] at hev
    have h2 : F.x i ^ F.system.deg =
        -∑ n ∈ Finset.range F.system.deg, F.φ (f.coeff n) * F.x i ^ n := by
      linear_combination hev
    rw [h2]
    exact neg_mem (Ideal.sum_mem _ fun n hn =>
      Ideal.mul_mem_right _ _ (hcoeff n (Finset.mem_range.mp hn)))
  exact (maximalIdeal.isMaximal D).isPrime.mem_of_pow_mem _ hpow

theorem admissibleParameters_exists_lin (hD : IsClassDD D) (F : WeightedProjection D) {y : D}
    (hy : y ∈ maximalIdeal D) :
    ∃ (α : Fin F.m → ResidueField D) (β : Fin F.n → ResidueField D),
      y - (∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j)) ∈ maximalIdeal D ^ 2 := by
  classical
  obtain ⟨h, hh⟩ := rootIdeal_exists_sub_mem F.surjective_eval (fun _ => 0) y
  have hh' : y - F.φ h ∈ Ideal.span (Set.range F.x) := by simpa using hh
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hh'
  have hxm : Ideal.span (Set.range F.x) ≤ maximalIdeal D :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact admissibleParameters_x_mem hD F i)
  have hφh : F.φ h ∈ maximalIdeal D := by
    have e : F.φ h = y - (y - F.φ h) := by ring
    rw [e]
    exact sub_mem hy (hxm hh')
  have hc : MvPowerSeries.constantCoeff h = 0 := by
    by_contra hne
    have hu : IsUnit h :=
      MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
    exact (mem_maximalIdeal _).mp hφh (hu.map F.φ)
  obtain ⟨g, hg⟩ := admissibleParameters_eq_sum_X hc
  refine ⟨fun i => residue D (d i), fun j => MvPowerSeries.constantCoeff (g j), ?_⟩
  have hy' : y = ∑ j, F.φ (g j) * F.φ (MvPowerSeries.X j) + ∑ i, d i * F.x i := by
    have e1 : F.φ h = ∑ j, F.φ (g j) * F.φ (MvPowerSeries.X j) := by
      rw [hg, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_comm]
    simp only [smul_eq_mul] at hd
    rw [hd, ← e1]
    ring
  have e2 : y - (∑ i, F.φ (MvPowerSeries.C (residue D (d i))) * F.x i +
      ∑ j, F.φ (MvPowerSeries.C (MvPowerSeries.constantCoeff (g j))) * F.φ (MvPowerSeries.X j)) =
      ∑ j, F.φ (g j - MvPowerSeries.C (MvPowerSeries.constantCoeff (g j))) * F.φ (MvPowerSeries.X j) +
        ∑ i, (d i - F.φ (MvPowerSeries.C (residue D (d i)))) * F.x i := by
    rw [hy']
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e2, pow_two]
  refine add_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_)
    (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ (admissibleParameters_x_mem hD F i))
  · exact admissibleParameters_map_mem F.isProjection
      (g := g j - MvPowerSeries.C (MvPowerSeries.constantCoeff (g j))) (by simp)
  · exact admissibleParameters_map_mem F.isProjection (g := MvPowerSeries.X j) (by simp)
  · rw [← residue_eq_zero_iff, map_sub, F.isProjection.residue_apply_C, sub_self]

end Span

theorem admissibleParameters_span (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) :
    maximalIdeal D ≤
      Ideal.span (Set.range fun k => φ (MvPowerSeries.X k)) ⊔ F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
  classical
  set κ := ResidueField D
  set J := Ideal.span (Set.range fun k => φ (MvPowerSeries.X k)) ⊔ F.ideal 1 ⊔
    maximalIdeal D ^ 2 with hJ
  intro y hy
  by_contra hyJ
  set m := maximalIdeal D with hm
  let cl : ∀ z : D, z ∈ m → CotangentSpace D := fun z hz => m.toCotangent ⟨z, hz⟩
  let W : Submodule κ (CotangentSpace D) :=
    { carrier := {v | ∃ z, ∃ hz : z ∈ m, z ∈ J ∧ cl z hz = v}
      add_mem' := by
        rintro _ _ ⟨z₁, hz₁, hJ₁, rfl⟩ ⟨z₂, hz₂, hJ₂, rfl⟩
        refine ⟨z₁ + z₂, add_mem hz₁ hz₂, add_mem hJ₁ hJ₂, ?_⟩
        show m.toCotangent ⟨z₁ + z₂, _⟩ = m.toCotangent ⟨z₁, hz₁⟩ + m.toCotangent ⟨z₂, hz₂⟩
        rw [← map_add]
        rfl
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by
        show m.toCotangent ⟨0, _⟩ = 0
        exact map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨z, hz, hJz, rfl⟩
        obtain ⟨d, rfl⟩ := residue_surjective c
        refine ⟨d * z, Ideal.mul_mem_left _ _ hz, Ideal.mul_mem_left _ _ hJz, ?_⟩
        show m.toCotangent ⟨d * z, _⟩ = residue D d • m.toCotangent ⟨z, hz⟩
        rw [show residue D d • m.toCotangent ⟨z, hz⟩ = d • m.toCotangent ⟨z, hz⟩ from
          algebraMap_smul κ d _, ← map_smul]
        rfl }
  have hmemW : ∀ z (hz : z ∈ m), z ∈ J → cl z hz ∈ W := fun z hz hzJ => ⟨z, hz, hzJ, rfl⟩
  have hcl_eq : ∀ z₁ z₂ (h₁ : z₁ ∈ m) (h₂ : z₂ ∈ m), z₁ - z₂ ∈ m ^ 2 → cl z₁ h₁ = cl z₂ h₂ :=
    fun z₁ z₂ h₁ h₂ h => (Ideal.toCotangent_eq (I := m) (x := ⟨z₁, h₁⟩) (y := ⟨z₂, h₂⟩)).mpr h
  have hyW : cl y hy ∉ W := by
    rintro ⟨z, hz, hzJ, hzy⟩
    apply hyJ
    have h1 : y - z ∈ m ^ 2 :=
      (Ideal.toCotangent_eq (I := m) (x := ⟨y, hy⟩) (y := ⟨z, hz⟩)).mp hzy.symm
    have h2 : y = (y - z) + z := by ring
    rw [h2]
    exact add_mem (Ideal.mem_sup_right h1) hzJ
  obtain ⟨lf, hly, hWker⟩ := Submodule.exists_le_ker_of_notMem hyW
  have hlW : ∀ z (hz : z ∈ m), z ∈ J → lf (cl z hz) = 0 := fun z hz hzJ =>
    LinearMap.mem_ker.mp (hWker (hmemW z hz hzJ))
  have hxm := admissibleParameters_x_mem hD F
  have htm : ∀ j, F.φ (MvPowerSeries.X j) ∈ m := fun j =>
    admissibleParameters_map_mem F.isProjection (g := MvPowerSeries.X j) (by simp)
  set b : Fin F.m → κ := fun i => lf (cl (F.x i) (hxm i)) with hb
  set c : Fin F.n → κ := fun j => lf (cl (F.φ (MvPowerSeries.X j)) (htm j)) with hc
  have hJ1 : F.ideal 1 ≤ J := le_sup_of_le_left le_sup_right
  have hb0 : b = 0 := by
    funext i
    exact hlW _ _ (hJ1 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
  have hc1 : ∀ j, F.w j = 1 → c j = 0 := by
    intro j hj
    refine hlW _ _ (hJ1 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ?_)))
    have hmono : familyMonomial F.centre.Y (Finsupp.single j 1) = MvPowerSeries.X j := by
      simp [familyMonomial, WeightedProjection.centre, Centre.standard, Finsupp.single_apply]
    rw [← hmono]
    apply F.centre.familyMonomial_mem_ideal
    rw [exponentWeight_single]
    exact le_of_eq hj.symm
  have hsm : ∀ (a : κ) (v : CotangentSpace D), F.φ (MvPowerSeries.C a) • v = a • v := by
    intro a v
    rw [← algebraMap_smul κ (F.φ (MvPowerSeries.C a)) v]
    congr 1
    exact F.isProjection.residue_apply_C a
  have hcl_lin : ∀ (α : Fin F.m → κ) (β : Fin F.n → κ) (hmem : ∑ i, F.φ (MvPowerSeries.C (α i)) *
      F.x i + ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j) ∈ m),
      lf (cl _ hmem) = ∑ i, α i * b i + ∑ j, β j * c j := by
    intro α β hmem
    have e : (⟨_, hmem⟩ : m) = ∑ i, F.φ (MvPowerSeries.C (α i)) • (⟨F.x i, hxm i⟩ : m) +
        ∑ j, F.φ (MvPowerSeries.C (β j)) • (⟨F.φ (MvPowerSeries.X j), htm j⟩ : m) := by
      apply Subtype.ext
      simp [smul_eq_mul]
    show lf (m.toCotangent ⟨_, hmem⟩) = _
    rw [e, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hsm, map_smul, smul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hsm, map_smul, smul_eq_mul]
  have hlin_mem : ∀ {z : D} (hz : z ∈ m) (α : Fin F.m → κ) (β : Fin F.n → κ),
      z - (∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j)) ∈ m ^ 2 →
      ∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j) ∈ m := by
    intro z hz α β h
    have e : ∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j) =
        z - (z - (∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i +
          ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j))) := by ring
    rw [e]
    exact sub_mem hz (Ideal.pow_le_self two_ne_zero h)
  obtain ⟨N, hN⟩ := hφ.exists_reduction
  have hkm : ∀ k, φ (MvPowerSeries.X k) ∈ m := fun k =>
    admissibleParameters_map_mem hφ.isProjection (g := MvPowerSeries.X k) (by simp)
  choose α β hαβ using fun k => admissibleParameters_exists_lin hD F (hkm k)
  have hval : ∀ k, ∑ i, (RingHom.id κ) (α k i) * b i + ∑ j, (RingHom.id κ) (β k j) * c j = 0 := by
    intro k
    have hmem := hlin_mem (hkm k) (α k) (β k) (hαβ k)
    have e1 := hcl_eq _ _ (hkm k) hmem (hαβ k)
    have e3 : lf (cl (φ (MvPowerSeries.X k)) (hkm k)) = 0 :=
      hlW _ _ (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)))
    simp only [RingHom.id_apply]
    rw [← hcl_lin (α k) (β k) hmem, ← e1, e3]
  have hred : m ^ (N + 1) ≤ Ideal.span (Set.range fun k => φ (MvPowerSeries.X k)) * m ^ N :=
    le_of_eq hN
  have hlead : ∀ (g : Fin F.m → κ) (P : Polynomial (MvPowerSeries (Fin F.n) κ)), P.Monic →
      P.map (algebraMap _ (FractionRing _)) =
        projectionCharpoly D F.φ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) →
      ∑ l ∈ Finset.range (P.natDegree + 1),
        admissibleLeadEval (RingHom.id κ) c F.w l (P.coeff (P.natDegree - l)) *
          (∑ i, (RingHom.id κ) (g i) * b i) ^ (P.natDegree - l) = 0 := by
    intro g P _ hP
    have hdeg : 1 ≤ P.natDegree := by
      have h1 := congrArg Polynomial.natDegree hP
      rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at h1
      rw [h1]
      unfold projectionCharpoly
      let _ := F.φ.toAlgebra
      have : IsDomain (MvPowerSeries (Fin F.n) κ) := NoZeroDivisors.to_isDomain _
      have hfin : Module.Finite (MvPowerSeries (Fin F.n) κ) D := F.isProjection.finite
      rw [dif_pos hfin, genericCharpoly_natDegree]
      have h2 := F.isCharacteristicSystem.deg_eq
      have h3 := F.system.deg_pos
      rw [h2] at h3
      exact h3
    rw [Finset.sum_eq_single P.natDegree]
    · rw [Nat.sub_self, pow_zero, mul_one]
      unfold admissibleLeadEval
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [admissibleLead_mem_exponents_iff] at hd
      obtain ⟨hd1, hd2⟩ := hd
      obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hd2
        omega
      have hcj := hc1 j (hd1 j hj)
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
        (by rw [hcj, zero_pow hj]), mul_zero]
    · intro l hl hne
      have hlt : l < P.natDegree := by
        have := Finset.mem_range.mp hl
        omega
      rw [hb0]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [zero_pow (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  obtain ⟨-, hc0⟩ := admissibleTangent_eq_zero hD F (RingHom.id κ) b c hlead
    (fun k => φ (MvPowerSeries.X k)) hred α β hαβ hval
  apply hly
  obtain ⟨α', β', h'⟩ := admissibleParameters_exists_lin hD F hy
  have hmem' := hlin_mem hy α' β' h'
  show lf (cl y hy) = 0
  rw [hcl_eq _ _ hy hmem' h', hcl_lin, hb0, hc0]
  simp

theorem admissibleParameters_exists_sub_mem (hD : IsClassDD D) (F : WeightedProjection D)
    {σ : Type*} [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D}
    (hφ : IsReductionProjection D φ) (d : D) :
    ∃ h : MvPowerSeries σ (ResidueField D), d - φ h ∈ F.ideal 1 := by
  classical
  have := hD.isNoetherianRing
  set m := maximalIdeal D
  set P := Ideal.span (Set.range fun k => φ (MvPowerSeries.X k))
  have hm : m ≤ P ⊔ F.ideal 1 := by
    have hspan := admissibleParameters_span hD F hφ
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) m.fg_of_isNoetherianRing
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact hspan
  let A := MvPowerSeries σ (ResidueField D)
  let _ : Algebra A D := φ.toAlgebra
  have hfin : Module.Finite A D := hφ.isProjection.finite
  set N : Submodule A D := Submodule.span A {(1 : D)} ⊔ (F.ideal 1).restrictScalars A with hNdef
  have hX : ∀ (k : σ) (e : D), e * φ (MvPowerSeries.X k) ∈
      maximalIdeal A • (⊤ : Submodule A D) := by
    intro k e
    have h1 : e * φ (MvPowerSeries.X k) = (MvPowerSeries.X k : A) • e := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [h1]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  have hP : ∀ z ∈ P, z ∈ maximalIdeal A • (⊤ : Submodule A D) := by
    intro z hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hz
    exact Submodule.sum_mem _ fun k _ => by rw [smul_eq_mul]; exact hX k (c k)
  have hNN : (⊤ : Submodule A D) ≤ N ⊔ maximalIdeal A • ⊤ := by
    intro e _
    set r := residue D e
    have he : e - φ (MvPowerSeries.C r) ∈ m := by
      rw [← residue_eq_zero_iff, map_sub, hφ.isProjection.residue_apply_C, sub_self]
    obtain ⟨p1, hp1, q1, hq1, hpq⟩ := Submodule.mem_sup.mp (hm he)
    have he' : e = (φ (MvPowerSeries.C r) + q1) + p1 := by
      have : e = φ (MvPowerSeries.C r) + (e - φ (MvPowerSeries.C r)) := by ring
      rw [this, ← hpq]
      ring
    rw [he']
    refine Submodule.add_mem_sup (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right ?_)) (hP p1 hp1)
    · refine Submodule.mem_span_singleton.mpr ⟨MvPowerSeries.C r, ?_⟩
      rw [Algebra.smul_def, mul_one]
      rfl
    · exact hq1
  have hN := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) hNN
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hN (Submodule.mem_top : d ∈ ⊤))
  obtain ⟨h, rfl⟩ := Submodule.mem_span_singleton.mp hu
  refine ⟨h, ?_⟩
  have h1 : h • (1 : D) = φ h := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [← huv, h1, add_sub_cancel_left]
  exact hv

theorem admissibleParameters_exists (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*}
    [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) :
    ∃ (e : Fin F.n ≃ σ) (Y : σ → MvPowerSeries σ (ResidueField D)), IsParameters Y ∧
      (∀ s, F.w s = 1 → φ (Y (e s)) ∈ F.ideal 1) ∧
      (∀ s, F.w s ≠ 1 → φ (Y (e s)) - F.φ (MvPowerSeries.X s) ∈ F.ideal 1) := by
  exact admissibleParametersExists_of_span hD F hφ (admissibleParameters_card_eq hD F hφ.isProjection)
    (admissibleParameters_span hD F hφ)

end LocalInvariant

end LargeCharacteristic

end
