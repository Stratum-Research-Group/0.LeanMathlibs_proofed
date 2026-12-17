import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.PBasis
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Invariant.TayAdmissible

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

namespace LocalInvariant

universe u

theorem baseChange_isLocalHom_of_isLocalCompletion {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {ι : A →+* B} (hι : IsLocalCompletion ι) : IsLocalHom ι := by
  refine ⟨fun a ha => ?_⟩
  by_contra h
  have hm : a ∈ maximalIdeal A := (mem_maximalIdeal a).2 h
  have h1 := hι.comap_pow 1
  rw [pow_one, pow_one] at h1
  rw [← h1, Ideal.mem_comap] at hm
  exact (mem_maximalIdeal _).1 hm ha

theorem baseChange_map_maximalIdeal_of_isLocalCompletion {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {ι : A →+* B} (hι : IsLocalCompletion ι) :
    (maximalIdeal A).map ι = maximalIdeal B := by
  have h1 := hι.comap_pow 1
  rw [pow_one, pow_one] at h1
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 h1.ge
  · have hfg : (maximalIdeal B).FG := (maximalIdeal B).fg_of_isNoetherianRing
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
    intro y hy
    obtain ⟨a, ha⟩ := hι.surjective_mod_pow 2 (Ideal.Quotient.mk _ y)
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at ha
    have hsq : maximalIdeal B ^ 2 ≤ maximalIdeal B := Ideal.pow_le_self two_ne_zero
    have hιa : ι a ∈ maximalIdeal B := by
      have := Ideal.add_mem _ (hsq ha) hy
      rwa [sub_add_cancel] at this
    have haA : a ∈ maximalIdeal A := by rw [← h1]; exact hιa
    have hy' : y = ι a - (ι a - y) := by ring
    rw [hy']
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem ι haA))
      (Submodule.mem_sup_right ?_)
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact ha

theorem baseChange_residue_surjective_of_isLocalCompletion {A B : Type*} [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] {ι : A →+* B} (hι : IsLocalCompletion ι)
    (c : ResidueField B) : ∃ a : A, residue B (ι a) = c := by
  obtain ⟨y, rfl⟩ := residue_surjective c
  obtain ⟨a, ha⟩ := hι.surjective_mod_pow 1 (Ideal.Quotient.mk _ y)
  rw [RingHom.comp_apply, pow_one] at ha
  exact ⟨a, ha⟩

private theorem baseChange_combination_map {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R')
    {p : ℕ} (hp : p ≠ 0) {ι : Type*} (b : ι → R) (a : (ι →₀ ℕ) →₀ R) :
    e (PBasis.combination p b a) =
      PBasis.combination p (fun i => e (b i)) (a.mapRange e (map_zero e)) := by
  unfold PBasis.combination PBasis.monomial
  rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp]), map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_pow, map_finsuppProd]
  simp [map_pow]

private theorem baseChange_isPBasis_map_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') {p : ℕ} (hp : p ≠ 0) {ι : Type*} {b : ι → R} (hb : IsPBasis p b) :
    IsPBasis p (fun i => e (b i)) := by
  refine ⟨fun a' ha' h0 => ?_, fun x' => ?_⟩
  · set a : (ι →₀ ℕ) →₀ R := a'.mapRange e.symm (map_zero _) with ha
    have hsupp : a.support = a'.support :=
      Finsupp.support_mapRange_of_injective (map_zero _) _ e.symm.injective
    have hcomb : PBasis.combination p b a = 0 := by
      apply e.injective
      rw [map_zero, baseChange_combination_map e hp b a]
      convert h0 using 2
      ext μ
      simp [ha]
    have ha0 := hb.isPIndependent a (fun μ hμ => ha' μ (hsupp ▸ hμ)) hcomb
    ext μ
    have := congrArg (fun f => e (f μ)) ha0
    simpa [ha] using this
  · obtain ⟨a, ha, hx⟩ := hb.isPGenerating (e.symm x')
    refine ⟨a.mapRange e (map_zero _), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have := baseChange_combination_map e hp b a
    rw [hx, RingEquiv.apply_symm_apply] at this
    exact this.symm

theorem baseChange_isPBasis_residue_of_isLocalCompletion {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {ι : A →+* B} (hι : IsLocalCompletion ι) {p : ℕ} [Fact p.Prime]
    {ιB : Type*} {b : ιB → A} (hb : IsPBasis p (fun i => residue A (b i))) :
    IsPBasis p (fun i => residue B (ι (b i))) := by
  have := baseChange_isLocalHom_of_isLocalCompletion hι
  have hbij : Function.Bijective (ResidueField.map ι) := by
    refine ⟨(ResidueField.map ι).injective, fun c => ?_⟩
    obtain ⟨a, ha⟩ := baseChange_residue_surjective_of_isLocalCompletion hι c
    exact ⟨residue A a, by rw [ResidueField.map_residue, ha]⟩
  have := baseChange_isPBasis_map_ringEquiv (RingEquiv.ofBijective _ hbij)
    (Fact.out : p.Prime).ne_zero hb
  simpa [ResidueField.map_residue] using this

theorem baseChange_isPSeparable_ringEquiv {k k' : Type*} [Field k] [Field k'] {p : ℕ}
    [Fact p.Prime] (e : k ≃+* k') : IsPSeparable p (e : k →+* k') := by
  intro s hs a ha h0
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set a' : (s →₀ ℕ) →₀ k := a.mapRange e.symm (map_zero _) with ha'
  have hsupp : a'.support = a.support :=
    Finsupp.support_mapRange_of_injective (map_zero _) _ e.symm.injective
  have hcomb : PBasis.combination p (Subtype.val : s → k) a' = 0 := by
    apply e.injective
    rw [map_zero, baseChange_combination_map e hp _ a']
    have hmr : Finsupp.mapRange e (map_zero e) a' = a := by
      ext μ
      simp [ha']
    rw [hmr]
    exact h0
  have ha0 := hs a' (fun μ hμ => ha μ (hsupp ▸ hμ)) hcomb
  ext μ
  have := congrArg (fun f => e (f μ)) ha0
  simpa [ha'] using this

theorem baseChange_charP_of_isClassDD {D : Type*} [CommRing D] [IsLocalRing D] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (hD : IsClassDD D) : CharP D p := by
  obtain ⟨n, φ, -, -⟩ := hD.exists_projection
  have h0 : (p : D) = 0 := by
    have : (p : MvPowerSeries (Fin n) (ResidueField D)) = 0 := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ResidueField D)), CharP.cast_eq_zero,
        map_zero]
    rw [← map_natCast φ, this, map_zero]
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 h0

theorem baseChange_exists_reductionProjection_comp_C {D : Type*} [CommRing D] [IsLocalRing D]
    (hD : IsClassDD D) {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsReductionProjection D φ) (i : ResidueField D →+* D)
    (hi : ∀ c, residue D (i c) = c) :
    ∃ φ' : MvPowerSeries (Fin n) (ResidueField D) →+* D, IsReductionProjection D φ' ∧
      φ'.comp MvPowerSeries.C = i ∧ ∀ k, φ' (MvPowerSeries.X k) = φ (MvPowerSeries.X k) := by
  classical
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hloc := hφ.isProjection.isLocalHom
  have hX : ∀ k, φ (MvPowerSeries.X k) ∈ maximalIdeal D := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  obtain ⟨φ', ⟨hC, hX', hpow⟩, -⟩ := substitution_existsUnique i (maximalIdeal D)
    (fun k => φ (MvPowerSeries.X k)) hX
  have hideal : projectionIdeal D φ' = projectionIdeal D φ := by
    simp only [projectionIdeal, hX']
  obtain ⟨N, hN⟩ := hφ.exists_reduction
  have hIm : projectionIdeal D φ ≤ maximalIdeal D := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hX k
  have hmI : maximalIdeal D ^ (N + 1) ≤ projectionIdeal D φ := by
    rw [hN]
    exact Ideal.mul_le_left (I := projectionIdeal D φ) (J := maximalIdeal D ^ N)
  have hart : IsArtinianRing (D ⧸ Ideal.span (Set.range fun k => φ (MvPowerSeries.X k))) := by
    apply IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    refine ⟨⟨(maximalIdeal.isMaximal D).isPrime, hIm⟩, fun q hq _ => ?_⟩
    have := hq.1
    exact Ideal.IsPrime.le_of_pow_le (hmI.trans hq.2)
  have hfin : φ'.Finite :=
    finite_of_coefficientField i hi (fun k => φ (MvPowerSeries.X k)) hX hart φ' hC hX'
  have hCc : ∀ c, φ' (MvPowerSeries.C c) = i c := fun c => by
    rw [← hC, RingHom.comp_apply]
  have hloc' : IsLocalHom φ' := ⟨fun v hv => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    have hv' : v ∈ seriesMaximalIdeal (Fin n) (ResidueField D) := mem_seriesMaximalIdeal.2 h0
    have h1 := hpow 1
    rw [pow_one, pow_one] at h1
    exact (mem_maximalIdeal _).1 (h1 (Ideal.mem_map_of_mem φ' hv')) hv⟩
  have hdomV : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  have hdim : ringKrullDim D = n := by
    let _ := φ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.isProjection.finite
    have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries (Fin n) (ResidueField D)) (B := D)
      hφ.isProjection.injective
    rw [ringKrullDim_mvPowerSeries] at h1
    rw [← h1]
    simp
  have hinj : Function.Injective φ' := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    let φ'' := RingHom.kerLift φ'
    let _ := φ''.toAlgebra
    have hint : (φ''.comp (Ideal.Quotient.mk (RingHom.ker φ'))).IsIntegral := by
      have : φ''.comp (Ideal.Quotient.mk (RingHom.ker φ')) = φ' :=
        RingHom.ext fun v => RingHom.kerLift_mk φ' v
      rw [this]
      exact hfin.to_isIntegral
    have : Algebra.IsIntegral (MvPowerSeries (Fin n) (ResidueField D) ⧸ RingHom.ker φ') D :=
      ⟨RingHom.IsIntegral.tower_top _ _ hint⟩
    have h1 := ringKrullDim_eq_of_isIntegral
      (A := MvPowerSeries (Fin n) (ResidueField D) ⧸ RingHom.ker φ') (B := D)
      (RingHom.kerLift_injective φ')
    have hV : ringKrullDim (MvPowerSeries (Fin n) (ResidueField D)) = n := by
      rw [ringKrullDim_mvPowerSeries]
      simp
    have h2 := ringKrullDim_quotient_lt (RingHom.ker φ') hne (by rw [hV]; exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top n))
    rw [h1, hdim, hV] at h2
    exact lt_irrefl _ h2
  refine ⟨φ', ⟨⟨hinj, hloc', fun c => by rw [hCc]; exact hi c, hfin⟩, ⟨N, by rw [hideal]; exact hN⟩⟩,
    hC, hX'⟩

theorem baseChangeCore_map_mem_span {D₂ : Type*} [CommRing D₂] {σ : Type*} [Fintype σ]
    {κ : Type*} [Field κ] (φ₂ : MvPowerSeries σ κ →+* D₂) {v : MvPowerSeries σ κ}
    (hv : MvPowerSeries.constantCoeff v = 0) :
    φ₂ v ∈ Ideal.span (Set.range fun s => φ₂ (MvPowerSeries.X s)) := by
  have h1 : v ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ κ)) :=
    MonicSystem.riTay_seriesMaximalIdeal_le_span (mem_seriesMaximalIdeal.2 hv)
  have h2 := Ideal.mem_map_of_mem φ₂ h1
  rwa [Ideal.map_span, ← Set.range_comp] at h2

theorem baseChangeCore_residue {D₂ : Type*} [CommRing D₂] [IsLocalRing D₂] {σ : Type*}
    [Fintype σ] (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂) (v : MvPowerSeries σ (ResidueField D₂)) :
    residue D₂ (φ₂ v) = MvPowerSeries.constantCoeff v := by
  have hJ : Ideal.span (Set.range fun s => φ₂ (MvPowerSeries.X s)) ≤ maximalIdeal D₂ := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact hX s
  have h0 : MvPowerSeries.constantCoeff (v - MvPowerSeries.C (MvPowerSeries.constantCoeff v)) = 0 := by
    simp
  have h1 := hJ (baseChangeCore_map_mem_span φ₂ h0)
  rw [← residue_eq_zero_iff, map_sub, map_sub, hC, sub_eq_zero] at h1
  exact h1

private theorem baseChangeCore_sup_pow_le {R : Type*} [CommRing R] (a b : Ideal R) (k : ℕ) :
    (a ⊔ b) ^ (k + 1) ≤ a ^ (k + 1) ⊔ b * (a ⊔ b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (a ⊔ b) ^ (k + 1 + 1) = (a ⊔ b) ^ (k + 1) * (a ⊔ b) := pow_succ _ _
      _ ≤ (a ^ (k + 1) ⊔ b * (a ⊔ b) ^ k) * (a ⊔ b) := Ideal.mul_mono_left ih
      _ ≤ a ^ (k + 1 + 1) ⊔ b * (a ⊔ b) ^ (k + 1) := by
        rw [Ideal.sup_mul, Ideal.mul_sup]
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [pow_succ]
          exact le_sup_left
        · rw [mul_comm]
          exact le_sup_of_le_right (Ideal.mul_mono_right (Ideal.pow_right_mono le_sup_left _))
        · rw [mul_assoc, ← pow_succ]
          exact le_sup_right

private theorem baseChangeCore_reduction {D₁ D₂ : Type*} [CommRing D₁] [IsLocalRing D₁]
    [CommRing D₂] [IsLocalRing D₂] (θ : D₁ →+* D₂)
    (hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂) {n : ℕ}
    {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁} {N : ℕ}
    (hN : maximalIdeal D₁ ^ (N + 1) = projectionIdeal D₁ φ₁ * maximalIdeal D₁ ^ N)
    {σ : Type*} (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂)
    (hθX : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ projectionIdeal D₂ φ₂)
    (hmax : maximalIdeal D₂ ≤
      (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range fun s => φ₂ (MvPowerSeries.X s))) :
    maximalIdeal D₂ ^ (N + 1) = projectionIdeal D₂ φ₂ * maximalIdeal D₂ ^ N := by
  set M := (maximalIdeal D₁).map θ
  set J := projectionIdeal D₂ φ₂ with hJdef
  have hJ : J ≤ maximalIdeal D₂ := by
    rw [hJdef, projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact hX s
  have hm2 : maximalIdeal D₂ = M ⊔ J := le_antisymm hmax (sup_le hθm hJ)
  apply le_antisymm
  · calc maximalIdeal D₂ ^ (N + 1) = (M ⊔ J) ^ (N + 1) := by rw [← hm2]
      _ ≤ M ^ (N + 1) ⊔ J * (M ⊔ J) ^ N := baseChangeCore_sup_pow_le M J N
      _ ≤ J * maximalIdeal D₂ ^ N := by
        rw [← hm2]
        refine sup_le ?_ le_rfl
        have h1 : M ^ (N + 1) = (projectionIdeal D₁ φ₁).map θ * M ^ N := by
          simp only [M]
          rw [← Ideal.map_pow, hN, Ideal.map_mul, Ideal.map_pow]
        rw [h1]
        refine Ideal.mul_mono ?_ (Ideal.pow_right_mono hθm N)
        rw [projectionIdeal, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact hθX k
  · rw [pow_succ']
    exact Ideal.mul_mono_left hJ

private theorem baseChangeCore_span {D₁ D₂ : Type*} [CommRing D₁] [IsLocalRing D₁]
    [CommRing D₂] [IsLocalRing D₂] [IsNoetherianRing D₂] (θ : D₁ →+* D₂) {n : ℕ}
    {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁} {N : ℕ}
    (hN : maximalIdeal D₁ ^ (N + 1) = projectionIdeal D₁ φ₁ * maximalIdeal D₁ ^ N)
    {σ : Type*} [Fintype σ] (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂)
    (hθX : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ projectionIdeal D₂ φ₂)
    (honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ)
    {r : ℕ} (e : Fin r → D₁)
    (he : ∀ d : D₁, ∃ c : Fin r → MvPowerSeries (Fin n) (ResidueField D₁), d = ∑ i, φ₁ (c i) * e i) :
    ∀ y : D₂, ∃ c : Fin r → MvPowerSeries σ (ResidueField D₂), y = ∑ i, φ₂ (c i) * θ (e i) := by
  classical
  let _ : Algebra (MvPowerSeries σ (ResidueField D₂)) D₂ := φ₂.toAlgebra
  set W : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂ :=
    Submodule.span (MvPowerSeries σ (ResidueField D₂)) (Set.range (θ ∘ e)) with hWdef
  set M := (maximalIdeal D₁).map θ with hMdef
  have hsmul : ∀ (v : MvPowerSeries σ (ResidueField D₂)) (y : D₂), v • y = φ₂ v * y :=
    fun v y => by rw [Algebra.smul_def]; rfl
  have hθW : ∀ d, θ d ∈ W := by
    intro d
    obtain ⟨c, rfl⟩ := he d
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul, ← RingHom.comp_apply θ φ₁, ← hcomp, RingHom.comp_apply, ← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hstep : ∀ k, ∀ y : D₂,
      y ∈ W ⊔ (M ^ k).restrictScalars (MvPowerSeries σ (ResidueField D₂)) := by
    intro k
    induction k with
    | zero => intro y; exact Submodule.mem_sup_right (by simp)
    | succ k ih =>
      intro y
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (ih y)
      refine add_mem (Submodule.mem_sup_left hw) ?_
      have hz' : z ∈ Ideal.span (θ '' ((maximalIdeal D₁ ^ k : Ideal D₁) : Set D₁)) := by
        have : z ∈ M ^ k := hz
        rw [hMdef, ← Ideal.map_pow] at this
        exact this
      obtain ⟨l, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz'
      rw [← hfg]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨a, ha, hga⟩ := (g i).2
      obtain ⟨v, hv⟩ := honto (f i)
      have hsplit : f i • (g i : D₂) = v • θ a + (f i - φ₂ v) * θ a := by
        rw [smul_eq_mul, hsmul, ← hga]
        ring
      rw [hsplit]
      refine add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (hθW a)))
        (Submodule.mem_sup_right ?_)
      show (f i - φ₂ v) * θ a ∈ M ^ (k + 1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hv (by rw [hMdef, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem θ ha)
  have hJm : projectionIdeal D₂ φ₂ ≤ maximalIdeal D₂ := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    exact hX s
  have hMJ : M ^ (N + 1) ≤ projectionIdeal D₂ φ₂ := by
    rw [hMdef, ← Ideal.map_pow, hN, Ideal.map_mul]
    refine Ideal.mul_le_left.trans ?_
    rw [projectionIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hθX k
  set I : Ideal (MvPowerSeries σ (ResidueField D₂)) := Ideal.span (Set.range MvPowerSeries.X) with hIdef
  have hItop : I • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) =
      (projectionIdeal D₂ φ₂).restrictScalars (MvPowerSeries σ (ResidueField D₂)) := by
    rw [Ideal.smul_top_eq_map, hIdef, Ideal.map_span, ← Set.range_comp]
    rfl
  have hE : ⨅ N : ℕ, I ^ N • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hm : ∀ N : ℕ, x ∈ maximalIdeal D₂ ^ N := fun N => by
      have h := (Submodule.mem_iInf _).1 hx N
      rw [Ideal.smul_top_eq_map, Ideal.map_pow, hIdef, Ideal.map_span, ← Set.range_comp] at h
      exact Ideal.pow_right_mono hJm N h
    have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D₂)
      (maximalIdeal.isMaximal D₂).ne_top
    have hx' : x ∈ ⨅ N : ℕ, maximalIdeal D₂ ^ N := (Submodule.mem_iInf _).2 hm
    rw [hk] at hx'
    exact hx'
  have hspan : W ⊔ I • (⊤ : Submodule (MvPowerSeries σ (ResidueField D₂)) D₂) = ⊤ := by
    rw [hItop, eq_top_iff]
    intro y _
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (hstep (N + 1) y)
    exact add_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right (hMJ hz))
  have hW := completeNakayama_span_eq_top I (Submodule.fg_span (Set.finite_range _)) hE
    (θ ∘ e) hspan
  intro y
  have hy : y ∈ W := by rw [hWdef, hW]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  exact ⟨c, by rw [← hc]; simp [hsmul]⟩

private theorem baseChangeCore_flat_relation {O D : Type*} [CommRing O] [CommRing D] (ψ : O →+* D)
    (hflat : ψ.Flat) {l : ℕ} (a : Fin l → O) (x : Fin l → D) (h : ∑ i, ψ (a i) * x i = 0) :
    ∃ (k : ℕ) (c : Fin l → Fin k → O) (y : Fin k → D),
      (∀ i, x i = ∑ j, ψ (c i j) * y j) ∧ ∀ j, ∑ i, a i * c i j = 0 := by
  let _ : Algebra O D := ψ.toAlgebra
  have : Module.Flat O D := hflat
  have h' : ∑ i, a i • x i = 0 := h
  obtain ⟨k, c, y, hy, hc⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := O) (M := D) (f := a) (x := x) h'
  exact ⟨k, c, y, hy, hc⟩

private theorem baseChangeCore_injective {O₁ D₁ D₂ V₁ V₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂] [CommRing V₁] [CommRing V₂] [IsLocalRing V₂]
    [IsNoetherianRing V₂] [Algebra V₁ V₂] [Algebra V₁ D₁] [Algebra V₂ D₂] [Algebra V₁ D₂]
    [IsScalarTower V₁ V₂ D₂] [Module.Finite V₁ D₁]
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →ₐ[V₁] D₂)
    (hflat : ((θ : D₁ →+* D₂).comp ι₁).Flat) (T : Ideal V₁)
    (hT1 : T.map (algebraMap V₁ D₁) ≤ maximalIdeal D₁)
    (hT2 : T.map (algebraMap V₁ V₂) ≤ maximalIdeal V₂) {N : ℕ}
    (hred : maximalIdeal D₁ ^ (N + 1) ≤ T.map (algebraMap V₁ D₁))
    (hres : ∀ d : D₁, ∃ v : V₁, d - algebraMap V₁ D₁ v ∈ maximalIdeal D₁)
    (hker : ∀ w : V₂, algebraMap V₂ D₂ w ∈ (maximalIdeal D₁).map θ →
      w ∈ T.map (algebraMap V₁ V₂))
    (hsurj : Function.Surjective
      (Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _))) :
    Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _)) := by
  classical
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _) with hΨdef
  have hΨ : ∀ v d, Ψ (v ⊗ₜ[V₁] d) = algebraMap V₂ D₂ v * θ d := fun v d => by
    rw [hΨdef, Algebra.TensorProduct.lift_tmul]
    rfl
  let incR : D₁ →+* V₂ ⊗[V₁] D₁ :=
    (Algebra.TensorProduct.includeRight : D₁ →ₐ[V₁] V₂ ⊗[V₁] D₁).toRingHom
  have hincR : ∀ d, incR d = 1 ⊗ₜ d := fun d => rfl
  have hΨincR : ∀ d, Ψ (incR d) = θ d := fun d => by rw [hincR, hΨ, map_one, one_mul]
  have hcompE : (algebraMap V₂ (V₂ ⊗[V₁] D₁)).comp (algebraMap V₁ V₂) =
      incR.comp (algebraMap V₁ D₁) := by
    ext c
    rw [RingHom.comp_apply, RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self_apply, hincR, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one]
  set IE : Ideal (V₂ ⊗[V₁] D₁) := (maximalIdeal D₁).map incR with hIE
  have hG1 : ∀ z : V₂ ⊗[V₁] D₁, ∃ w : V₂, z - algebraMap V₂ _ w ∈ IE := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul v d =>
      obtain ⟨c, hc⟩ := hres d
      refine ⟨v * algebraMap V₁ V₂ c, ?_⟩
      have h1 : (v * algebraMap V₁ V₂ c) ⊗ₜ[V₁] (1 : D₁) = v ⊗ₜ[V₁] algebraMap V₁ D₁ c := by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      have h2 : v ⊗ₜ[V₁] d - algebraMap V₂ (V₂ ⊗[V₁] D₁) (v * algebraMap V₁ V₂ c) =
          (v ⊗ₜ[V₁] (1 : D₁)) * incR (d - algebraMap V₁ D₁ c) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, h1, hincR,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub]
      rw [h2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hc)
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨w₁, hw₁⟩ := h₁
      obtain ⟨w₂, hw₂⟩ := h₂
      refine ⟨w₁ + w₂, ?_⟩
      have : z₁ + z₂ - algebraMap V₂ (V₂ ⊗[V₁] D₁) (w₁ + w₂) =
          (z₁ - algebraMap V₂ _ w₁) + (z₂ - algebraMap V₂ _ w₂) := by
        rw [map_add]
        ring
      rw [this]
      exact Ideal.add_mem _ hw₁ hw₂
  have hΨc : (Ψ : V₂ ⊗[V₁] D₁ →+* D₂).comp incR = (θ : D₁ →+* D₂) := RingHom.ext hΨincR
  have hIEmap : IE.map (Ψ : V₂ ⊗[V₁] D₁ →+* D₂) ≤ (maximalIdeal D₁).map θ := by
    rw [hIE, Ideal.map_map, hΨc]
    rfl
  have hTE : ∀ w ∈ T.map (algebraMap V₁ V₂), algebraMap V₂ (V₂ ⊗[V₁] D₁) w ∈ IE := by
    intro w hw
    have : (T.map (algebraMap V₁ V₂)).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) ≤ IE := by
      rw [Ideal.map_map, hcompE, ← Ideal.map_map, hIE]
      exact Ideal.map_mono hT1
    exact this (Ideal.mem_map_of_mem _ hw)
  have hG2 : RingHom.ker Ψ ≤ IE := by
    intro z hz
    obtain ⟨w, hw⟩ := hG1 z
    have h1 : Ψ (z - algebraMap V₂ _ w) ∈ (maximalIdeal D₁).map θ :=
      hIEmap (Ideal.mem_map_of_mem (Ψ : V₂ ⊗[V₁] D₁ →+* D₂) hw)
    rw [map_sub, RingHom.mem_ker.1 hz, zero_sub, Ideal.neg_mem_iff, AlgHom.commutes] at h1
    have h2 := hTE w (hker w h1)
    have : z = (z - algebraMap V₂ (V₂ ⊗[V₁] D₁) w) + algebraMap V₂ _ w := by ring
    rw [this]
    exact Ideal.add_mem _ hw h2
  have hIE' : IE = I.map (incR.comp ι₁) := by rw [hIE, ← hI, Ideal.map_map]
  have hF : RingHom.ker Ψ ⊓ IE ≤ IE * RingHom.ker Ψ := by
    rintro z ⟨hzK, hzI⟩
    rw [hIE'] at hzI
    obtain ⟨l, f, g, hfg⟩ := Submodule.mem_span_set'.1 hzI
    choose a ha hga using fun i => (g i).2
    have hsum : ∑ i, ((θ : D₁ →+* D₂).comp ι₁) (a i) * Ψ (f i) = 0 := by
      have h0 := RingHom.mem_ker.1 hzK
      rw [← hfg, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, map_mul, ← hga i, RingHom.comp_apply, RingHom.comp_apply, hΨincR, mul_comm]
      rfl
    obtain ⟨k, c, y, hy, hc⟩ := baseChangeCore_flat_relation _ hflat a (fun i => Ψ (f i)) hsum
    choose w hw using fun j => hsurj (y j)
    set kk : Fin l → V₂ ⊗[V₁] D₁ := fun i => f i - ∑ j, (incR.comp ι₁) (c i j) * w j with hkkdef
    have hkk : ∀ i, kk i ∈ RingHom.ker Ψ := by
      intro i
      rw [RingHom.mem_ker, hkkdef, map_sub, map_sum, hy i, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hw j, RingHom.comp_apply incR ι₁, hΨincR]
      rfl
    have hz : z = ∑ i, (incR.comp ι₁) (a i) * kk i := by
      rw [← hfg]
      simp only [hkkdef, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      have h0 : ∀ j, ∑ i, (incR.comp ι₁) (a i) * ((incR.comp ι₁) (c i j) * w j) = 0 := by
        intro j
        simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hc j, map_zero, zero_mul]
      simp only [h0, Finset.sum_const_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← hga i, mul_comm]
    rw [hz, hIE']
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha i)) (hkk i)
  have hK1 : RingHom.ker Ψ ≤ IE * RingHom.ker Ψ := fun z hz => hF ⟨hz, hG2 hz⟩
  have hKpow : ∀ m : ℕ, RingHom.ker Ψ ≤ IE ^ m * RingHom.ker Ψ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc RingHom.ker Ψ ≤ IE * RingHom.ker Ψ := hK1
        _ ≤ IE * (IE ^ m * RingHom.ker Ψ) := Ideal.mul_mono_right ih
        _ = IE ^ (m + 1) * RingHom.ker Ψ := by rw [← mul_assoc, pow_succ']
  have hIEN : IE ^ (N + 1) ≤ (maximalIdeal V₂).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) := by
    rw [hIE, ← Ideal.map_pow]
    calc ((maximalIdeal D₁) ^ (N + 1)).map incR ≤ (T.map (algebraMap V₁ D₁)).map incR :=
          Ideal.map_mono hred
      _ = (T.map (algebraMap V₁ V₂)).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)) := by
          rw [Ideal.map_map, Ideal.map_map, hcompE]
      _ ≤ _ := Ideal.map_mono hT2
  set K' : Submodule V₂ (V₂ ⊗[V₁] D₁) := (RingHom.ker Ψ).restrictScalars V₂ with hK'def
  have hmk : ∀ a ∈ (maximalIdeal V₂).map (algebraMap V₂ (V₂ ⊗[V₁] D₁)),
      ∀ k ∈ RingHom.ker Ψ, a * k ∈ maximalIdeal V₂ • K' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      intro k hk
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem_smul hv hk
    | zero => intro k _; rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => intro k hk; rw [add_mul]; exact add_mem (hx k hk) (hy k hk)
    | smul e x _ hx =>
      intro k hk
      rw [smul_eq_mul, mul_comm e x, mul_assoc]
      exact hx _ (Ideal.mul_mem_left _ e hk)
  have hK'le : K' ≤ maximalIdeal V₂ • K' := by
    intro z hz
    have h1 : z ∈ IE ^ (N + 1) * RingHom.ker Ψ := hKpow (N + 1) hz
    exact Submodule.mul_induction_on h1 (fun a ha k hk => hmk a (hIEN ha) k hk)
      (fun _ _ hx hy => add_mem hx hy)
  have : IsNoetherian V₂ (V₂ ⊗[V₁] D₁) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have hK'0 : K' = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal V₂) K'
    (IsNoetherian.noetherian K') hK'le (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  rw [injective_iff_map_eq_zero]
  intro z hz
  have : z ∈ K' := RingHom.mem_ker.2 hz
  rw [hK'0] at this
  exact this

private theorem baseChangeCore_genericCharpoly_algEquiv {R E E' : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R E'] [Module.Finite R E] [Module.Finite R E']
    (f : E ≃ₐ[R] E') (x : E) : genericCharpoly R E' (f x) = genericCharpoly R E x := by
  unfold genericCharpoly
  let F : FractionRing R ⊗[R] E ≃ₐ[FractionRing R] FractionRing R ⊗[R] E' :=
    Algebra.TensorProduct.congr AlgEquiv.refl f
  have hF : F (1 ⊗ₜ x) = 1 ⊗ₜ f x := by simp [F]
  have key : F.toLinearEquiv.conj
      (Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E) (1 ⊗ₜ x)) =
      Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E') (1 ⊗ₜ f x) := by
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply]
    show F ((1 ⊗ₜ x) * F.symm z) = (1 ⊗ₜ f x) * z
    rw [map_mul, AlgEquiv.apply_symm_apply, hF]
  rw [← key, LinearEquiv.charpoly_conj]

private theorem baseChangeCore_tensorAbstract {O₁ D₁ D₂ V₁ V₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂] [CommRing V₁] [IsDomain V₁] [CommRing V₂]
    [IsDomain V₂] [IsLocalRing V₂] [IsNoetherianRing V₂] [Algebra V₁ V₂] [Algebra V₁ D₁]
    [Algebra V₂ D₂] [Algebra V₁ D₂] [IsScalarTower V₁ V₂ D₂] [Module.Finite V₁ D₁]
    (hinj₀ : Function.Injective (algebraMap V₁ V₂))
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →ₐ[V₁] D₂)
    (hflat : ((θ : D₁ →+* D₂).comp ι₁).Flat) (T : Ideal V₁)
    (hT1 : T.map (algebraMap V₁ D₁) ≤ maximalIdeal D₁)
    (hT2 : T.map (algebraMap V₁ V₂) ≤ maximalIdeal V₂) {N : ℕ}
    (hred : maximalIdeal D₁ ^ (N + 1) ≤ T.map (algebraMap V₁ D₁))
    (hres : ∀ d : D₁, ∃ v : V₁, d - algebraMap V₁ D₁ v ∈ maximalIdeal D₁)
    (hker : ∀ w : V₂, algebraMap V₂ D₂ w ∈ (maximalIdeal D₁).map θ →
      w ∈ T.map (algebraMap V₁ V₂))
    {r : ℕ} (e : Fin r → D₁)
    (hgen : ∀ y : D₂, ∃ c : Fin r → V₂, y = ∑ i, algebraMap V₂ D₂ (c i) * θ (e i)) :
    Module.Finite V₂ D₂ ∧ genericRank V₂ D₂ = genericRank V₁ D₁ ∧
      ∀ (i : FractionRing V₁ →+* FractionRing V₂),
        (∀ v, i (algebraMap _ _ v) = algebraMap _ _ (algebraMap V₁ V₂ v)) →
        ∀ [Module.Finite V₂ D₂] (x : D₁),
          genericCharpoly V₂ D₂ (θ x) = (genericCharpoly V₁ D₁ x).map i := by
  classical
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) θ (fun _ _ => Commute.all _ _)
    with hΨdef
  have hΨ : ∀ v d, Ψ (v ⊗ₜ[V₁] d) = algebraMap V₂ D₂ v * θ d := fun v d => by
    rw [hΨdef, Algebra.TensorProduct.lift_tmul]
    rfl
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨c, rfl⟩ := hgen y
    exact ⟨∑ i, c i ⊗ₜ e i, by simp only [map_sum, hΨ]⟩
  have hinj := baseChangeCore_injective ι₁ I hI θ hflat T hT1 hT2 hred hres hker hsurj
  let eΨ := AlgEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  have hfin : Module.Finite V₂ D₂ := Module.Finite.equiv eΨ.toLinearEquiv
  refine ⟨hfin, ?_, fun i hi _ x => ?_⟩
  · rw [← genericRank_baseChange (R' := V₂) hinj₀ (E := D₁)]
    unfold genericRank
    exact ((eΨ.toLinearEquiv.baseChange _ (FractionRing V₂) _ _).finrank_eq).symm
  · have h3 : θ x = eΨ (1 ⊗ₜ x) := by
      show θ x = Ψ (1 ⊗ₜ x)
      rw [hΨ, map_one, one_mul]
    rw [h3, baseChangeCore_genericCharpoly_algEquiv, genericCharpoly_baseChange hinj₀]
    congr 1
    refine IsLocalization.ringHom_ext (nonZeroDivisors V₁) ?_
    ext v
    rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap, hi]
    rfl

private theorem baseChangeCore_tensor {O₁ D₁ D₂ : Type*} [CommRing O₁] [CommRing D₁]
    [IsLocalRing D₁] [CommRing D₂] [IsLocalRing D₂]
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →+* D₂)
    (hflat : (θ.comp ι₁).Flat) {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) {σ : Type*} [Fintype σ]
    (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hθ₀ : Function.Injective θ₀) (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (hθ₀X : ∀ k, MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)) = 0)
    (hker : ∀ v, φ₂ v ∈ (maximalIdeal D₁).map θ →
      v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k)))
    {r : ℕ} (e : Fin r → D₁)
    (hgen : ∀ y : D₂, ∃ c : Fin r → MvPowerSeries σ (ResidueField D₂),
      y = ∑ i, φ₂ (c i) * θ (e i)) :
    φ₂.Finite ∧ projectionRank D₂ φ₂ = projectionRank D₁ φ₁ ∧
      ∀ (i : FractionRing (MvPowerSeries (Fin n) (ResidueField D₁)) →+*
          FractionRing (MvPowerSeries σ (ResidueField D₂))),
        (∀ v, i (algebraMap _ _ v) = algebraMap _ _ (θ₀ v)) →
        ∀ x : D₁, projectionCharpoly D₂ φ₂ (θ x) = (projectionCharpoly D₁ φ₁ x).map i := by
  classical
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂)) :=
    θ₀.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := φ₁.toAlgebra
  let _ : Algebra (MvPowerSeries σ (ResidueField D₂)) D₂ := φ₂.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₂ := (φ₂.comp θ₀).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField D₁))
      (MvPowerSeries σ (ResidueField D₂)) D₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin₁ : Module.Finite (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := hφ₁.isProjection.finite
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D₁)) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries σ (ResidueField D₂)) := NoZeroDivisors.to_isDomain _
  have hloc₁ := hφ₁.isProjection.isLocalHom
  let θ' : D₁ →ₐ[MvPowerSeries (Fin n) (ResidueField D₁)] D₂ :=
    { θ with
      commutes' := fun v => by
        show θ (φ₁ v) = φ₂ (θ₀ v)
        rw [← RingHom.comp_apply θ φ₁, ← hcomp, RingHom.comp_apply] }
  have hXm : ∀ k, φ₁ (MvPowerSeries.X k) ∈ maximalIdeal D₁ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  have hT1 : (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) D₁) ≤ maximalIdeal D₁ := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hXm k
  have hT2 : (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂))) ≤
        maximalIdeal (MvPowerSeries σ (ResidueField D₂)) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    show ¬ IsUnit (MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)))
    rw [hθ₀X k]
    exact not_isUnit_zero
  obtain ⟨N, hN⟩ := hφ₁.exists_reduction
  have hred : maximalIdeal D₁ ^ (N + 1) ≤ (Ideal.span (Set.range MvPowerSeries.X)).map
      (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) D₁) := by
    rw [hN, Ideal.map_span, ← Set.range_comp]
    exact Ideal.mul_le_left.trans (le_of_eq rfl)
  have hres : ∀ d : D₁, ∃ v : MvPowerSeries (Fin n) (ResidueField D₁),
      d - algebraMap _ D₁ v ∈ maximalIdeal D₁ := fun d =>
    ⟨MvPowerSeries.C (residue D₁ d), by
      rw [← residue_eq_zero_iff, map_sub]
      show residue D₁ d - residue D₁ (φ₁ (MvPowerSeries.C (residue D₁ d))) = 0
      rw [hφ₁.isProjection.residue_apply_C, sub_self]⟩
  have hker' : ∀ w : MvPowerSeries σ (ResidueField D₂),
      algebraMap _ D₂ w ∈ (maximalIdeal D₁).map θ' →
        w ∈ (Ideal.span (Set.range MvPowerSeries.X)).map
          (algebraMap (MvPowerSeries (Fin n) (ResidueField D₁)) (MvPowerSeries σ (ResidueField D₂))) := by
    intro w hw
    rw [Ideal.map_span, ← Set.range_comp]
    exact hker w hw
  obtain ⟨hfin, hrank, hchar⟩ := baseChangeCore_tensorAbstract (V₁ := MvPowerSeries (Fin n) (ResidueField D₁))
    (V₂ := MvPowerSeries σ (ResidueField D₂)) hθ₀ ι₁ I hI θ' hflat _ hT1 hT2 hred hres hker' e hgen
  refine ⟨hfin, hrank, fun i hi x => ?_⟩
  have h1 : projectionCharpoly D₂ φ₂ (θ x) =
      genericCharpoly (MvPowerSeries σ (ResidueField D₂)) D₂ (θ x) := by
    rw [projectionCharpoly, dif_pos hfin]
  have h2 : projectionCharpoly D₁ φ₁ x =
      genericCharpoly (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ x := by
    rw [projectionCharpoly, dif_pos hfin₁]
  rw [h1, h2]
  exact hchar i hi x

private theorem baseChangeCore_eval₂ {V₁ V₂ D₁ D₂ : Type*} [CommRing V₁] [CommRing V₂] [CommRing D₁]
    [CommRing D₂] (φ₁ : V₁ →+* D₁) (φ₂ : V₂ →+* D₂) (θ₀ : V₁ →+* V₂) (θ : D₁ →+* D₂)
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁) {m : ℕ} (x : Fin m → D₁) (P : MvPolynomial (Fin m) V₁) :
    MvPolynomial.eval₂Hom φ₂ (θ ∘ x) (P.map θ₀) = θ (MvPolynomial.eval₂Hom φ₁ x P) := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, hcomp,
    MvPolynomial.eval₂_comp_left]

theorem baseChangeCore {O₁ D₁ D₂ : Type u} [CommRing O₁] [CommRing D₁] [IsLocalRing D₁]
    [CommRing D₂] [IsLocalRing D₂] [IsNoetherianRing D₂] [IsAdicComplete (maximalIdeal D₂) D₂]
    (ι₁ : O₁ →+* D₁) (I : Ideal O₁) (hI : I.map ι₁ = maximalIdeal D₁) (θ : D₁ →+* D₂)
    (hflat : (θ.comp ι₁).Flat) (hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂) {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) {σ : Type*} [Fintype σ]
    (φ₂ : MvPowerSeries σ (ResidueField D₂) →+* D₂)
    (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+* MvPowerSeries σ (ResidueField D₂))
    (hθ₀ : Function.Injective θ₀) (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c)
    (hX : ∀ s, φ₂ (MvPowerSeries.X s) ∈ maximalIdeal D₂)
    (honto : ∀ y : D₂, ∃ v, y - φ₂ v ∈ (maximalIdeal D₁).map θ)
    (hker : ∀ v, φ₂ v ∈ (maximalIdeal D₁).map θ →
      v ∈ Ideal.span (Set.range fun k => θ₀ (MvPowerSeries.X k)))
    (hmax : maximalIdeal D₂ ≤
      (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range fun s => φ₂ (MvPowerSeries.X s))) :
    IsReductionProjection D₂ φ₂ ∧
      ∀ (m : ℕ) (x : Fin m → D₁)
        (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
            IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map θ₀) := by
  classical
  obtain ⟨N, hN⟩ := hφ₁.exists_reduction
  have hloc₁ := hφ₁.isProjection.isLocalHom
  have hXm : ∀ k, φ₁ (MvPowerSeries.X k) ∈ maximalIdeal D₁ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  have hθ₀X : ∀ k, MvPowerSeries.constantCoeff (θ₀ (MvPowerSeries.X k)) = 0 := fun k => by
    rw [← baseChangeCore_residue φ₂ hC hX, ← RingHom.comp_apply φ₂ θ₀, hcomp, RingHom.comp_apply,
      residue_eq_zero_iff]
    exact hθm (Ideal.mem_map_of_mem θ (hXm k))
  have hθX : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ projectionIdeal D₂ φ₂ := fun k => by
    rw [← RingHom.comp_apply θ φ₁, ← hcomp, RingHom.comp_apply]
    exact baseChangeCore_map_mem_span φ₂ (hθ₀X k)
  have hred := baseChangeCore_reduction θ hθm hN φ₂ hX hθX hmax
  obtain ⟨r, e, he⟩ : ∃ (r : ℕ) (e : Fin r → D₁), ∀ d : D₁,
      ∃ c : Fin r → MvPowerSeries (Fin n) (ResidueField D₁), d = ∑ i, φ₁ (c i) * e i := by
    let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := φ₁.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D₁)) D₁ := hφ₁.isProjection.finite
    obtain ⟨r, e, hspan⟩ := Module.Finite.exists_fin (R := MvPowerSeries (Fin n) (ResidueField D₁))
      (M := D₁)
    refine ⟨r, e, fun d => ?_⟩
    have hd : d ∈ Submodule.span (MvPowerSeries (Fin n) (ResidueField D₁)) (Set.range e) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
    exact ⟨c, by rw [← hc]; rfl⟩
  have hgen := baseChangeCore_span θ hN φ₂ θ₀ hcomp hX hθX honto e he
  obtain ⟨hfin₂, hrank, hchar⟩ :=
    baseChangeCore_tensor ι₁ I hI θ hflat hφ₁ φ₂ θ₀ hθ₀ hcomp hθ₀X hker e hgen
  obtain ⟨f₀, hf₀⟩ := exists_isCharacteristicSystem hφ₁.isProjection (fun _ : Fin 1 => (1 : D₁))
  have hpos : 0 < projectionRank D₁ φ₁ := hf₀.deg_eq ▸ f₀.deg_pos
  have : IsDomain (MvPowerSeries σ (ResidueField D₂)) := NoZeroDivisors.to_isDomain _
  have hinj₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    let _ : Algebra (MvPowerSeries σ (ResidueField D₂)) D₂ := φ₂.toAlgebra
    have : Module.Finite (MvPowerSeries σ (ResidueField D₂)) D₂ := hfin₂
    have h0 : genericRank (MvPowerSeries σ (ResidueField D₂)) D₂ = 0 :=
      genericRank_eq_zero_iff.2 ⟨v, hv0, fun y => by
        rw [Algebra.smul_def]
        show φ₂ v * y = 0
        rw [hv, zero_mul]⟩
    have h1 : projectionRank D₂ φ₂ = 0 := h0
    omega
  have hloc₂ : IsLocalHom φ₂ := ⟨fun v hv => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    have h1 := baseChangeCore_residue φ₂ hC hX v
    rw [h0, residue_eq_zero_iff] at h1
    exact (mem_maximalIdeal _).1 h1 hv⟩
  refine ⟨⟨⟨hinj₂, hloc₂, hC, hfin₂⟩, ⟨N, hred⟩⟩, fun m x f hx hf => ⟨?_, ?_⟩⟩
  · intro y
    obtain ⟨c, rfl⟩ := hgen y
    choose P hP using fun i => hx (e i)
    refine ⟨∑ i, MvPolynomial.C (c i) * (P i).map θ₀, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPolynomial.eval₂Hom_C, baseChangeCore_eval₂ φ₁ φ₂ θ₀ θ hcomp x, hP i]
  · have : IsDomain (MvPowerSeries (Fin n) (ResidueField D₁)) := NoZeroDivisors.to_isDomain _
    let ι : FractionRing (MvPowerSeries (Fin n) (ResidueField D₁)) →+*
        FractionRing (MvPowerSeries σ (ResidueField D₂)) :=
      IsFractionRing.lift (A := MvPowerSeries (Fin n) (ResidueField D₁))
        (K := FractionRing (MvPowerSeries (Fin n) (ResidueField D₁)))
        (g := (algebraMap (MvPowerSeries σ (ResidueField D₂))
          (FractionRing (MvPowerSeries σ (ResidueField D₂)))).comp θ₀)
        ((IsFractionRing.injective _ _).comp hθ₀)
    have hι : ∀ v, ι (algebraMap _ _ v) = algebraMap _ _ (θ₀ v) := fun v => by
      simp [ι, IsFractionRing.lift_algebraMap]
    refine ⟨by rw [MonicSystem.map_deg, hf.deg_eq, hrank], fun i => ?_⟩
    rw [Function.comp_apply, hchar ι hι (x i), ← hf.map_eq i, MonicSystem.map_f,
      Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext v
    · exact (hι v).symm

end LocalInvariant

end LargeCharacteristic

end
