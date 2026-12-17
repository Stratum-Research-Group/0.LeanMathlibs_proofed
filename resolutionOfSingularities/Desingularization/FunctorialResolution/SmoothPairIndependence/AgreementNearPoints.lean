import Desingularization.FunctorialResolution.SmoothPairIndependence.SmoothMapPair.SmoothMapPair
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution

noncomputable section

section

variable {B L Bs L' : Type u} [CommRing B] [CommRing L] [Algebra B L] [CommRing Bs] [CommRing L'] [Algebra Bs L']
  [Algebra B Bs] (s : B) [IsLocalization.Away s Bs] (ψ : L →+* L')
  (hψ : ∀ x : B, ψ (algebraMap B L x) = algebraMap Bs L' (algebraMap B Bs x))

include hψ in
theorem exists_pow_mul_adjoin (U : Set L) {r : L'} (hr : r ∈ Algebra.adjoin Bs (ψ '' U)) :
    ∃ (n : ℕ) (x : L), x ∈ Algebra.adjoin B U ∧ algebraMap Bs L' (algebraMap B Bs s) ^ n * r = ψ x := by
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨u, hu, rfl⟩ := hr
    exact ⟨0, u, Algebra.subset_adjoin hu, by simp⟩
  | algebraMap c =>
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers s) c
    refine ⟨m, algebraMap B L b, Subalgebra.algebraMap_mem _ b, ?_⟩
    simp only at hc
    rw [hψ, ← hc, map_mul, map_pow, map_pow, mul_comm]
  | add x y _ _ hx hy =>
    obtain ⟨n₁, x₁, hx₁, e₁⟩ := hx
    obtain ⟨n₂, x₂, hx₂, e₂⟩ := hy
    refine ⟨n₁ + n₂, algebraMap B L s ^ n₂ * x₁ + algebraMap B L s ^ n₁ * x₂,
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) _) hx₁)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) _) hx₂), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hψ, ← e₁, ← e₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n₁, x₁, hx₁, e₁⟩ := hx
    obtain ⟨n₂, x₂, hx₂, e₂⟩ := hy
    refine ⟨n₁ + n₂, x₁ * x₂, Subalgebra.mul_mem _ hx₁ hx₂, ?_⟩
    rw [map_mul, ← e₁, ← e₂]
    ring

include hψ in
theorem exists_pow_mul_span (U S : Set L) {z : L'}
    (hz : z ∈ Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S)) :
    ∃ (n : ℕ) (x : L), x ∈ Submodule.span (Algebra.adjoin B U) S ∧
      algebraMap Bs L' (algebraMap B Bs s) ^ n * z = ψ x := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨0, u, Submodule.subset_span hu, by simp⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, x₁, hx₁, e₁⟩ := hx
    obtain ⟨n₂, x₂, hx₂, e₂⟩ := hy
    have h₁ : algebraMap B L s ^ n₂ * x₁ ∈ Submodule.span (Algebra.adjoin B U) S := by
      have := Submodule.smul_mem _ (⟨_, Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) n₂⟩ : Algebra.adjoin B U) hx₁
      simpa [Subalgebra.smul_def] using this
    have h₂ : algebraMap B L s ^ n₁ * x₂ ∈ Submodule.span (Algebra.adjoin B U) S := by
      have := Submodule.smul_mem _ (⟨_, Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ s) n₁⟩ : Algebra.adjoin B U) hx₂
      simpa [Subalgebra.smul_def] using this
    refine ⟨n₁ + n₂, _, Submodule.add_mem _ h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hψ, ← e₁, ← e₂]
    ring
  | smul r x _ hx =>
    obtain ⟨n₁, x₁, hx₁, e₁⟩ := exists_pow_mul_adjoin s ψ hψ U r.2
    obtain ⟨n₂, x₂, hx₂, e₂⟩ := hx
    have h₁ : x₁ * x₂ ∈ Submodule.span (Algebra.adjoin B U) S := by
      have := Submodule.smul_mem _ (⟨x₁, hx₁⟩ : Algebra.adjoin B U) hx₂
      simpa [Subalgebra.smul_def] using this
    refine ⟨n₁ + n₂, x₁ * x₂, h₁, ?_⟩
    rw [Subalgebra.smul_def, map_mul, ← e₁, ← e₂]
    ring

include hψ in
theorem exists_smul_mem_of_away (hker : ∀ z : L, ψ z = 0 → ∃ n : ℕ, s ^ n • z = 0) {P : Ideal B} [hP : P.IsPrime]
    (hs : s ∉ P) (U S : Set L) {a : L} {t : Bs} (ht : t ∉ P.map (algebraMap B Bs))
    (h : t • ψ a ∈ Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S)) :
    ∃ b : B, b ∉ P ∧ b • a ∈ Submodule.span (Algebra.adjoin B U) S := by
  obtain ⟨n, z, hz, e⟩ := exists_pow_mul_span s ψ hψ U S h
  obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers s) t
  simp only at hc
  have hcP : c ∉ P := by
    intro hcP
    apply ht
    have hu : IsUnit (algebraMap B Bs (s ^ m)) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit s (S := Bs)).pow m
    exact (Ideal.mul_unit_mem_iff_mem _ hu).1 (hc ▸ Ideal.mem_map_of_mem _ hcP)
  have hzero : ψ (algebraMap B L (s ^ n * c) * a - algebraMap B L (s ^ m) * z) = 0 := by
    rw [map_pow] at hc
    simp only [map_sub, map_mul, map_pow, hψ]
    rw [← e, ← hc, Algebra.smul_def]
    simp only [map_mul, map_pow]
    ring
  obtain ⟨N, hN⟩ := hker _ hzero
  refine ⟨s ^ N * (s ^ n * c), fun hm => ?_, ?_⟩
  · rcases hP.mem_or_mem hm with h1 | h1
    · exact hs (hP.mem_of_pow_mem _ h1)
    · rcases hP.mem_or_mem h1 with h2 | h2
      · exact hs (hP.mem_of_pow_mem _ h2)
      · exact hcP h2
  · have : (s ^ N * (s ^ n * c)) • a = (s ^ N * s ^ m) • z := by
      simp only [Algebra.smul_def]
      rw [Algebra.smul_def, mul_sub, sub_eq_zero] at hN
      simpa [map_mul, mul_assoc] using hN
    rw [this]
    exact Submodule.smul_of_tower_mem _ _ hz

include hψ in
theorem agreeNear_of_away_map (hker : ∀ z : L, ψ z = 0 → ∃ n : ℕ, s ^ n • z = 0) {P : Ideal B} [P.IsPrime]
    (hs : s ∉ P) (U S₁ S₂ : Set L) (hS₁ : S₁.Finite) (hS₂ : S₂.Finite)
    (h : SubmodulesAgreeAtPrime (P.map (algebraMap B Bs))
      ((Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₁)).restrictScalars Bs)
      ((Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₂)).restrictScalars Bs)) :
    SubmodulesAgreeAtPrime P ((Submodule.span (Algebra.adjoin B U) S₁).restrictScalars B)
      ((Submodule.span (Algebra.adjoin B U) S₂).restrictScalars B) := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  exact agreeNear_of_forall hS₁ hS₂
    (fun a ha => exists_smul_mem_of_away s ψ hψ hker hs U S₂ ht
      (h₁ _ (Submodule.subset_span ⟨a, ha, rfl⟩)))
    (fun a ha => exists_smul_mem_of_away s ψ hψ hker hs U S₁ ht
      (h₂ _ (Submodule.subset_span ⟨a, ha, rfl⟩)))

end

section

variable {B : Type u} [CommRing B] (s : B) (Bs : Type u) [CommRing Bs] [Algebra B Bs] [IsLocalization.Away s Bs]

def fractionRingMap : FractionRing B →+* FractionRing Bs :=
  IsLocalization.map (FractionRing Bs) (algebraMap B Bs)
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Bs)

theorem fractionRingMap_algebraMap (x : B) :
    fractionRingMap s Bs (algebraMap B (FractionRing B) x) = algebraMap Bs (FractionRing Bs) (algebraMap B Bs x) :=
  IsLocalization.map_eq _ _

theorem fractionRingMap_eq_zero (z : FractionRing B) (hz : fractionRingMap s Bs z = 0) : ∃ n : ℕ, s ^ n • z = 0 := by
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors B) z
  simp only at hd
  have h1 : algebraMap Bs (FractionRing Bs) (algebraMap B Bs a) = 0 := by
    rw [← fractionRingMap_algebraMap s Bs, ← hd, map_mul, hz, zero_mul]
  have h2 : algebraMap B Bs a = 0 := by
    rw [← map_zero (algebraMap Bs (FractionRing Bs))] at h1
    exact IsFractionRing.injective Bs (FractionRing Bs) h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) Bs a).1 h2
  refine ⟨n, ?_⟩
  have hu : IsUnit (algebraMap B (FractionRing B) (d : B)) := IsLocalization.map_units _ d
  apply (hu.mul_left_eq_zero).1
  rw [Algebra.smul_def, mul_assoc, hd, ← map_mul]
  simp only at hn
  rw [hn, map_zero]

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem blowupCenterClause_of_away (C : ChartChain A K) (y : Ideal B) [y.IsPrime] (hs : s ∉ y)
    (φ₁ φ₂ : K →+* FractionRing B)
    (h : GeneratorSpansAgreeNear C (y.map (algebraMap B Bs)) ((fractionRingMap s Bs).comp φ₁) ((fractionRingMap s Bs).comp φ₂)) :
    GeneratorSpansAgreeNear C y φ₁ φ₂ := by
  intro i i'
  refine agreeNear_of_away_map s (fractionRingMap s Bs) (fractionRingMap_algebraMap s Bs) (fractionRingMap_eq_zero s Bs) hs
    (φ₁ '' (C.firstChart i : Set K) ∪ φ₂ '' (C.firstChart i' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) ?_
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  exact h i i'

theorem secondCenterClause_of_away (C : ChartChain A K) (y : Ideal B) [y.IsPrime] (hs : s ∉ y)
    (φ₁ φ₂ : K →+* FractionRing B)
    (h : RefinedGeneratorSpansAgreeNear C (y.map (algebraMap B Bs)) ((fractionRingMap s Bs).comp φ₁) ((fractionRingMap s Bs).comp φ₂)) :
    RefinedGeneratorSpansAgreeNear C y φ₁ φ₂ := by
  intro i l i' l'
  refine agreeNear_of_away_map s (fractionRingMap s Bs) (fractionRingMap_algebraMap s Bs) (fractionRingMap_eq_zero s Bs) hs
    (φ₁ '' (C.secondChart i l : Set K) ∪ φ₂ '' (C.secondChart i' l' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) ?_
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  exact h i l i' l'

theorem isPrime_map_away (y : Ideal B) [hy : y.IsPrime] (hs : s ∉ y) : (y.map (algebraMap B Bs)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) Bs y hy
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime s).2 hs)

theorem comap_map_away (y : Ideal B) [hy : y.IsPrime] (hs : s ∉ y) :
    (y.map (algebraMap B Bs)).comap (algebraMap B Bs) = y :=
  IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) Bs hy
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime s).2 hs)

theorem infinite_residueField_away (y : Ideal B) [y.IsPrime] (hs : s ∉ y) [Infinite y.ResidueField] :
    letI := isPrime_map_away s Bs y hs
    Infinite (y.map (algebraMap B Bs)).ResidueField :=
  letI := isPrime_map_away s Bs y hs
  Infinite.of_injective _ (Ideal.ResidueField.map y (y.map (algebraMap B Bs)) (algebraMap B Bs)
    (comap_map_away s Bs y hs).symm).injective

end

section

variable {B L Bs L' : Type u} [CommRing B] [CommRing L] [Algebra B L] [CommRing Bs] [CommRing L'] [Algebra Bs L']
  [Algebra B Bs] (s : B) [IsLocalization.Away s Bs] (ψ : L →+* L')
  (hψ : ∀ x : B, ψ (algebraMap B L x) = algebraMap Bs L' (algebraMap B Bs x))

include hψ in
theorem map_mem_adjoin (U : Set L) {x : L} (hx : x ∈ Algebra.adjoin B U) : ψ x ∈ Algebra.adjoin Bs (ψ '' U) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap b => rw [hψ]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

include hψ in
theorem map_mem_span (U S : Set L) {x : L} (hx : x ∈ Submodule.span (Algebra.adjoin B U) S) :
    ψ x ∈ Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have := Submodule.smul_mem _ (⟨ψ r, map_mem_adjoin ψ hψ U r.2⟩ : Algebra.adjoin Bs (ψ '' U)) hx
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    simpa [Subalgebra.smul_def] using this

include hψ in
theorem agreeNear_map_away {P : Ideal B} [P.IsPrime] (hs : s ∉ P) (U S₁ S₂ : Set L) (hS₁ : S₁.Finite)
    (hS₂ : S₂.Finite)
    (h : SubmodulesAgreeAtPrime P ((Submodule.span (Algebra.adjoin B U) S₁).restrictScalars B)
      ((Submodule.span (Algebra.adjoin B U) S₂).restrictScalars B)) :
    SubmodulesAgreeAtPrime (P.map (algebraMap B Bs))
      ((Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₁)).restrictScalars Bs)
      ((Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₂)).restrictScalars Bs) := by
  have := isPrime_map_away s Bs P hs
  obtain ⟨t, ht, h₁, h₂⟩ := h
  have ht' : algebraMap B Bs t ∉ P.map (algebraMap B Bs) := by
    intro hm
    apply ht
    rw [← comap_map_away s Bs P hs]
    exact hm
  have key : ∀ (S₁ S₂ : Set L), (∀ x ∈ Submodule.span (Algebra.adjoin B U) S₁,
      t • x ∈ Submodule.span (Algebra.adjoin B U) S₂) →
      ∀ a ∈ ψ '' S₁, ∃ b : Bs, b ∉ P.map (algebraMap B Bs) ∧
        b • a ∈ Submodule.span (Algebra.adjoin Bs (ψ '' U)) (ψ '' S₂) := by
    rintro S₁ S₂ hh _ ⟨a, ha, rfl⟩
    refine ⟨algebraMap B Bs t, ht', ?_⟩
    have := map_mem_span ψ hψ U S₂ (hh a (Submodule.subset_span ha))
    rw [Algebra.smul_def, map_mul, hψ] at this
    rwa [Algebra.smul_def]
  exact agreeNear_of_forall (hS₁.image _) (hS₂.image _) (key S₁ S₂ h₁) (key S₂ S₁ h₂)

end

section

open AlgebraicGeometry

theorem smooth_free_away {A B : Type u} [CommRing A] [CommRing B] (s : B) (Bs : Type u) [CommRing Bs] [Algebra B Bs]
    [IsLocalization.Away s Bs] [Nontrivial Bs] (a : A →+* B) (l : ℕ) (hsm : a.Smooth)
    (hfree : letI := a.toAlgebra; Module.Free B (KaehlerDifferential A B) ∧
      Module.finrank B (KaehlerDifferential A B) = l) :
    ((algebraMap B Bs).comp a).Smooth ∧
      (letI := ((algebraMap B Bs).comp a).toAlgebra; Module.Free Bs (KaehlerDifferential A Bs) ∧
        Module.finrank Bs (KaehlerDifferential A Bs) = l) := by
  refine ⟨RingHom.Smooth.comp hsm (RingHom.Smooth.holdsForLocalizationAway Bs s), ?_⟩
  let _ : Algebra A B := a.toAlgebra
  let _ : Algebra A Bs := ((algebraMap B Bs).comp a).toAlgebra
  have _ : IsScalarTower A B Bs := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.FormallyEtale B Bs := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  have _ : Nontrivial B := (algebraMap B Bs).domain_nontrivial
  obtain ⟨hF, hr⟩ := hfree
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A B Bs
  refine ⟨Module.Free.of_equiv e, ?_⟩
  rw [← e.finrank_eq, Module.finrank_baseChange, hr]

theorem nontrivial_away {B : Type u} [CommRing B] (s : B) (Bs : Type u) [CommRing Bs] [Algebra B Bs]
    [IsLocalization.Away s Bs] (y : Ideal B) [y.IsPrime] (hs : s ∉ y) : Nontrivial Bs := by
  have := isPrime_map_away s Bs y hs
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact this.ne_top (Subsingleton.elim _ _)

def algHomAway {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (s : B)
    (a : A →ₐ[k] B) : A →ₐ[k] Localization.Away s :=
  { toRingHom := (algebraMap B (Localization.Away s)).comp a
    commutes' := fun r => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
      rw [AlgHom.coe_toRingHom, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }

def SmoothMapPair.away {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {𝔞 IS : Ideal A} {B : Type u} [CommRing B] [Algebra k B]
    (P : SmoothMapPair k A K 𝔞 IS B (FractionRing B)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    SmoothMapPair k A K 𝔞 IS (Localization.Away s) (FractionRing (Localization.Away s)) :=
  have _ : Nontrivial (Localization.Away s) := nontrivial_away s _ y hs
  have h₁ := smooth_free_away s (Localization.Away s) (P.a₁ : A →+* B) P.relativeDimension P.smooth₁ P.free₁
  have h₂ := smooth_free_away s (Localization.Away s) (P.a₂ : A →+* B) P.relativeDimension P.smooth₂ P.free₂
  { a₁ := algHomAway s P.a₁
    a₂ := algHomAway s P.a₂
    smooth₁ := h₁.1
    smooth₂ := h₂.1
    relativeDimension := P.relativeDimension
    free₁ := h₁.2
    free₂ := h₂.2
    map_first_ideal_eq := by
      change Ideal.map ((algebraMap B (Localization.Away s)).comp (P.a₁ : A →+* B)) 𝔞 =
        Ideal.map ((algebraMap B (Localization.Away s)).comp (P.a₂ : A →+* B)) 𝔞
      rw [← Ideal.map_map, ← Ideal.map_map]
      exact congrArg _ P.map_first_ideal_eq
    map_second_ideal_eq := by
      change Ideal.map ((algebraMap B (Localization.Away s)).comp (P.a₁ : A →+* B)) IS =
        Ideal.map ((algebraMap B (Localization.Away s)).comp (P.a₂ : A →+* B)) IS
      rw [← Ideal.map_map, ← Ideal.map_map]
      exact congrArg _ P.map_second_ideal_eq
    φ₁ := (fractionRingMap s (Localization.Away s)).comp P.φ₁
    φ₂ := (fractionRingMap s (Localization.Away s)).comp P.φ₂
    comp_algebraMap₁ := RingHom.ext fun x => by
      have := RingHom.congr_fun P.comp_algebraMap₁ x
      simp only [RingHom.coe_comp, Function.comp_apply] at this ⊢
      rw [this, fractionRingMap_algebraMap]
      rfl
    comp_algebraMap₂ := RingHom.ext fun x => by
      have := RingHom.congr_fun P.comp_algebraMap₂ x
      simp only [RingHom.coe_comp, Function.comp_apply] at this ⊢
      rw [this, fractionRingMap_algebraMap]
      rfl }

theorem SmoothMapPair.away_relativeDimension {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {𝔞 IS : Ideal A} {B : Type u} [CommRing B] [Algebra k B]
    (P : SmoothMapPair k A K 𝔞 IS B (FractionRing B)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    (P.away s y hs).relativeDimension = P.relativeDimension := rfl

theorem SmoothMapPair.away_φ₁ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {𝔞 IS : Ideal A} {B : Type u} [CommRing B] [Algebra k B]
    (P : SmoothMapPair k A K 𝔞 IS B (FractionRing B)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    (P.away s y hs).φ₁ = (fractionRingMap s (Localization.Away s)).comp P.φ₁ := rfl

theorem SmoothMapPair.away_φ₂ {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    {𝔞 IS : Ideal A} {B : Type u} [CommRing B] [Algebra k B]
    (P : SmoothMapPair k A K 𝔞 IS B (FractionRing B)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    (P.away s y hs).φ₂ = (fractionRingMap s (Localization.Away s)).comp P.φ₂ := rfl

end

section

instance finiteType_away {k B : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (s : B) :
    Algebra.FiniteType k (Localization.Away s) :=
  have : Algebra.FinitePresentation B (Localization.Away s) := IsLocalization.Away.finitePresentation s
  Algebra.FiniteType.trans (S := B) ‹_› inferInstance

theorem rank_or_infinite_away {B : Type u} [CommRing B] (s : B) (Bs : Type u) [CommRing Bs] [Algebra B Bs]
    [IsLocalization.Away s Bs] (y : Ideal B) [y.IsPrime] (hs : s ∉ y) {l : ℕ}
    (h : l = 0 ∨ Infinite y.ResidueField) :
    letI := isPrime_map_away s Bs y hs
    l = 0 ∨ Infinite (y.map (algebraMap B Bs)).ResidueField := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (infinite_residueField_away s Bs y hs)

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {𝔞 IS : Ideal A} {B : Type u} [CommRing B] [Algebra k B]

theorem blowupCenterClause_pairAway (C : ChartChain A K) (P : SmoothMapPair k A K 𝔞 IS B (FractionRing B)) (s : B)
    (y : Ideal B) [y.IsPrime] (hs : s ∉ y) (h : GeneratorSpansAgreeNear C y P.φ₁ P.φ₂) :
    GeneratorSpansAgreeNear C (y.map (algebraMap B (Localization.Away s))) (P.away s y hs).φ₁ (P.away s y hs).φ₂ := by
  intro i i'
  have := agreeNear_map_away s (fractionRingMap s (Localization.Away s)) (fractionRingMap_algebraMap s _) hs
    (P.φ₁ '' (C.firstChart i : Set K) ∪ P.φ₂ '' (C.firstChart i' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) (h i i')
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp] at this
  exact this

end

section

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes

attribute [local instance] globalSectionsAlgebra

theorem independence_of_smooth_pair_of_clauses (hB : CommonSmoothChartOfSmoothPair.{u}) (hN : GeneratorSpansAgreeForSmoothPairs.{u}) (hJ : RefinedSpansAgreeForSmoothPairs.{u}) : Desingularization.FunctorialResolution.ChartChainCanonicalOfInvariantCover.{u} := by
  intro k _ _ _ p _ _ j R W w G hρ F ι Λ _ _ Ach ci cj hh J k₀ d C hPsi hPI hC hJV hNn hJN hJI
  let _ : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
  intro Y hY y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
  obtain ⟨hft, hred, ⟨a₁, a₂, ha₁, ha₂⟩, s, l, hs, hl, hsm⟩ :=
    hB k p j R W w G.isAffine G.isGeneric G.singularIdeal_eq_prime Y hY y hgen b₁ b₂ hb₁ hb₂
  let Bs := Localization.Away s
  have : Algebra.FinitePresentation Γ(Y.scheme, ⊤) Bs := IsLocalization.Away.finitePresentation (S := Bs) s
  have : Algebra.FiniteType k Bs := Algebra.FiniteType.trans (S := Γ(Y.scheme, ⊤)) hft inferInstance
  have : IsReduced Bs := inferInstance
  let ψ := fractionRingMap s Bs
  let ys := (primeOfPoint Y hY y).asIdeal.map (algebraMap Γ(Y.scheme, ⊤) Bs)
  have hys : ys.IsPrime := isPrime_map_away s Bs _ hs
  let c₁ : Γ(W.scheme, ⊤) →ₐ[k] Bs :=
    { toRingHom := (algebraMap Γ(Y.scheme, ⊤) Bs).comp b₁.f.appTop.hom
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [← ha₁, AlgHom.coe_toRingHom, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  let c₂ : Γ(W.scheme, ⊤) →ₐ[k] Bs :=
    { toRingHom := (algebraMap Γ(Y.scheme, ⊤) Bs).comp b₂.f.appTop.hom
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [← ha₂, AlgHom.coe_toRingHom, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  have h₁ := hsm b₁ (by simp)
  have h₂ := hsm b₂ (by simp)
  let P : SmoothMapPair k Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) G.towerIdeal (singularLocusIdeal R W) Bs (FractionRing Bs) :=
    { a₁ := c₁
      a₂ := c₂
      smooth₁ := h₁.1
      smooth₂ := h₂.1
      relativeDimension := l
      free₁ := h₁.2
      free₂ := h₂.2
      map_first_ideal_eq := by
        change Ideal.map ((algebraMap Γ(Y.scheme, ⊤) Bs).comp b₁.f.appTop.hom) G.towerIdeal =
          Ideal.map ((algebraMap Γ(Y.scheme, ⊤) Bs).comp b₂.f.appTop.hom) G.towerIdeal
        rw [← Ideal.map_map, ← Ideal.map_map, G.towerIdeal_canonical Y hY b₁ b₂]
      map_second_ideal_eq := by
        change Ideal.map ((algebraMap Γ(Y.scheme, ⊤) Bs).comp b₁.f.appTop.hom) (singularLocusIdeal R W) =
          Ideal.map ((algebraMap Γ(Y.scheme, ⊤) Bs).comp b₂.f.appTop.hom) (singularLocusIdeal R W)
        rw [← Ideal.map_map, ← Ideal.map_map, Desingularization.FunctorialResolution.singular_locus_ideal_canonical k p j R W Y G.isAffine hY b₁,
          Desingularization.FunctorialResolution.singular_locus_ideal_canonical k p j R W Y G.isAffine hY b₂]
      φ₁ := ψ.comp φ₁
      φ₂ := ψ.comp φ₂
      comp_algebraMap₁ := RingHom.ext fun x => by
        simp only [RingHom.coe_comp, Function.comp_apply, hφ₁]
        exact fractionRingMap_algebraMap s Bs _
      comp_algebraMap₂ := RingHom.ext fun x => by
        simp only [RingHom.coe_comp, Function.comp_apply, hφ₂]
        exact fractionRingMap_algebraMap s Bs _ }
  have hnn : GeneratorSpansAgreeNear C ys P.φ₁ P.φ₂ := hN k p j R W w G C hC hNn Bs P ys
  have hl' : P.relativeDimension = 0 ∨ Infinite ys.ResidueField := by
    rcases hl with hl | hl
    · exact Or.inl hl
    · exact Or.inr (infinite_residueField_away s Bs _ hs)
  have hjj : RefinedGeneratorSpansAgreeNear C ys P.φ₁ P.φ₂ :=
    hJ k p j R W w G hρ F ι Λ Ach ci cj hh J k₀ d C hPsi hPI hC hJV hNn hJN hJI Bs P ys hl' hnn
  exact ⟨blowupCenterClause_of_away s Bs C _ hs φ₁ φ₂ hnn, secondCenterClause_of_away s Bs C _ hs φ₁ φ₂ hjj⟩

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
