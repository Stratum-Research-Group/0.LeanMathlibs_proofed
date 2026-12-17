import Foliation.AllRanks.Global.Assembly.OverlapClauseStatements
import Foliation.AllRanks.Global.Assembly.OverlapCommonKummerRefinement
import Foliation.Statement.ProjectiveLineModel

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section Alg
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnit_iff_inv_mem_subalgebra (O : Subalgebra k E) (x : O) : IsUnit x ↔ (x : E) ≠ 0 ∧ (x : E)⁻¹ ∈ O := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : O) : E) * ((↑u⁻¹ : O) : E) = 1 := by
      rw [← Subalgebra.coe_mul, u.mul_inv, Subalgebra.coe_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact (↑u⁻¹ : O).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (by simp [h0])⟩

noncomputable def centreOnSubalgebra (O₁ : Subalgebra k E) [IsLocalRing O₁] (C : Subalgebra k E) (h : C ≤ O₁) : Ideal C :=
  (IsLocalRing.maximalIdeal O₁).comap (Subalgebra.inclusion h).toRingHom

theorem centreOnSubalgebra_isPrime (O₁ : Subalgebra k E) [IsLocalRing O₁] (C : Subalgebra k E) (h : C ≤ O₁) :
    (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C h).IsPrime := by
  unfold Foliation.AllRanks.Global.Assembly.centreOnSubalgebra; infer_instance

theorem mem_centreOnSubalgebra (O₁ : Subalgebra k E) [IsLocalRing O₁] (C : Subalgebra k E) (h : C ≤ O₁) (c : C) :
    c ∈ Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C h ↔ IsNonunitIn (O₁ : Set E) (c : E) := by
  rw [Foliation.AllRanks.Global.Assembly.centreOnSubalgebra, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Foliation.AllRanks.Global.Assembly.isUnit_iff_inv_mem_subalgebra]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion, IsNonunitIn]
  tauto

private theorem exists_mul_pow_mem_of_mem_awaySubalgebra (C : Subalgebra k E) {r : E} (hrC : r ∈ C) (hr : r ≠ 0) :
    ∀ z ∈ Foliation.Curves.GaloisCharts.awaySubalgebra k C r, ∃ n : ℕ, z * r ^ n ∈ C := by
  let S : Subalgebra k E :=
    { carrier := {z | ∃ n : ℕ, z * r ^ n ∈ C}
      mul_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : x * y * r ^ (n + m) = (x * r ^ n) * (y * r ^ m) := by ring
        rw [this]; exact C.mul_mem hn hm
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : (x + y) * r ^ (n + m) = (x * r ^ n) * r ^ m + (y * r ^ m) * r ^ n := by ring
        rw [this]
        exact C.add_mem (C.mul_mem hn (C.pow_mem hrC m)) (C.mul_mem hm (C.pow_mem hrC n))
      algebraMap_mem' := fun c => ⟨0, by simpa using C.algebraMap_mem c⟩ }
  have hle : Foliation.Curves.GaloisCharts.awaySubalgebra k C r ≤ S := by
    show Algebra.adjoin k (insert r⁻¹ (C : Set E)) ≤ S
    refine Algebra.adjoin_le ?_
    rintro z (rfl | hz)
    · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ hr]; exact C.one_mem⟩
    · exact ⟨0, by simpa using hz⟩
  intro z hz
  exact hle hz

private theorem isLocalizationAway_awaySubalgebra (C : Subalgebra k E) (r : C) (hr : (r : E) ≠ 0)
    (hle : C ≤ Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) :
    letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    IsLocalization.Away r (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) := by
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hcoe : ∀ c : C, ((algebraMap C (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) c : _) : E) = c := fun c => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (algebraMap C _ (r ^ n))
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [Foliation.AllRanks.Global.Assembly.isUnit_iff_inv_mem_subalgebra, hcoe]
    exact ⟨hr, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  · intro z
    obtain ⟨n, hn⟩ := Foliation.AllRanks.Global.Assembly.exists_mul_pow_mem_of_mem_awaySubalgebra C r.2 hr z z.2
    refine ⟨⟨⟨_, hn⟩, ⟨r ^ n, n, rfl⟩⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, hcoe, SubmonoidClass.coe_pow]
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : E) = y := by simpa only [hcoe] using congrArg Subtype.val h
    rw [Subtype.ext this]

private theorem isLocalizationAtPrime_of_coe_eq_localizationSet (C O : Subalgebra k E) (Q : Ideal C) [Q.IsPrime] (hCO : C ≤ O)
    (hO : (O : Set E) = localizationSet k C Q) :
    letI := (Subalgebra.inclusion hCO).toRingHom.toAlgebra
    IsLocalization.AtPrime O Q := by
  letI := (Subalgebra.inclusion hCO).toRingHom.toAlgebra
  have hcoe : ∀ c : C, ((algebraMap C O c : O) : E) = c := fun c => rfl
  have hne : ∀ b : C, b ∉ Q → (b : E) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact Q.zero_mem)
  apply Foliation.Curves.LocalToGlobal.isLocalization_atPrime_of_units_of_fractions
  · intro x y h
    exact Subtype.ext (by simpa only [hcoe] using congrArg Subtype.val h)
  · intro b hb
    rw [Foliation.AllRanks.Global.Assembly.isUnit_iff_inv_mem_subalgebra, hcoe]
    refine ⟨hne b hb, ?_⟩
    have : (b : E)⁻¹ ∈ (O : Set E) := by rw [hO]; exact ⟨1, b, hb, by simp⟩
    exact this
  · intro z
    have hz : (z : E) ∈ (O : Set E) := z.2
    rw [hO] at hz
    obtain ⟨a, b, hb, hab⟩ := hz
    refine ⟨a, b, hb, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hcoe, hcoe, hab, div_mul_cancel₀ _ (hne b hb)]

def IsFGWithLocalizationAtCentre (O₁ : Subalgebra k E) [IsLocalRing O₁] (C : Subalgebra k E) : Prop :=
  C.FG ∧ ∃ h : C ≤ O₁, (O₁ : Set E) = localizationSet k C (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C h)

theorem isFGWithLocalizationAtCentre_of_le (O₁ : Subalgebra k E) [IsLocalRing O₁] {C C' : Subalgebra k E} (hC : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ C)
    (hCC' : C ≤ C') (hfg : C'.FG) (h' : C' ≤ O₁) : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ C' := by
  obtain ⟨-, hCO, hloc⟩ := hC
  refine ⟨hfg, h', Set.Subset.antisymm ?_ ?_⟩
  · rw [hloc]
    rintro z ⟨a, b, hb, rfl⟩
    refine ⟨Subalgebra.inclusion hCC' a, Subalgebra.inclusion hCC' b, ?_, rfl⟩
    rw [Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra] at hb ⊢
    exact hb
  · rintro z ⟨a, b, hb, rfl⟩
    rw [Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra] at hb
    simp only [IsNonunitIn, not_or, not_not] at hb
    rw [div_eq_mul_inv]
    exact O₁.mul_mem (h' a.2) hb.2

theorem isFGWithLocalizationAtCentre_awaySubalgebra_and_etale (O₁ : Subalgebra k E) [IsLocalRing O₁] {C : Subalgebra k E} (hC : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ C)
    (r : C) (hr : ¬ IsNonunitIn (O₁ : Set E) (r : E)) :
    Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) ∧
      ∃ hle : C ≤ Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E), (Subalgebra.inclusion hle).toRingHom.Etale := by
  have hr' : (r : E) ≠ 0 ∧ (r : E)⁻¹ ∈ O₁ := by
    have h := hr
    simp only [IsNonunitIn, not_or, not_not] at h
    exact ⟨h.1, h.2⟩
  obtain ⟨hfg, hCO, -⟩ := id hC
  have hle : C ≤ Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E) := fun c hc =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ hc)
  have hAO : Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E) ≤ O₁ := by
    show Algebra.adjoin k _ ≤ O₁
    refine Algebra.adjoin_le ?_
    rintro z (rfl | hz)
    · exact hr'.2
    · exact hCO hz
  have hAfg : (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)).FG := by
    classical
    obtain ⟨s, hs⟩ := hfg
    refine ⟨insert (r : E)⁻¹ s, ?_⟩
    rw [Finset.coe_insert]
    apply le_antisymm
    · apply Algebra.adjoin_mono
      refine Set.insert_subset_insert ?_
      rw [← hs]; exact Algebra.subset_adjoin
    · show Algebra.adjoin k _ ≤ Algebra.adjoin k _
      refine Algebra.adjoin_le ?_
      rintro z (rfl | hz)
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · rw [← hs] at hz
        exact Algebra.adjoin_mono (Set.subset_insert _ _) hz
  refine ⟨Foliation.AllRanks.Global.Assembly.isFGWithLocalizationAtCentre_of_le O₁ hC hle hAfg hAO, hle, ?_⟩
  letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := Foliation.AllRanks.Global.Assembly.isLocalizationAway_awaySubalgebra C r hr'.1 hle
  exact Algebra.Etale.of_isLocalizationAway r

theorem exists_awaySubalgebra_etale_of_formallyEtale (O₁ : Subalgebra k E) [IsLocalRing O₁] {C : Subalgebra k E} (hC : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ C)
    (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (φ : B →ₐ[k] E)
    (hφC : ∀ b, φ b ∈ C) (hφO : ∀ b, φ b ∈ O₁) (hfe : (φ.codRestrict O₁ hφO).toRingHom.FormallyEtale) :
    ∃ r : C, ¬ IsNonunitIn (O₁ : Set E) (r : E) ∧
      ∀ h : ∀ b, φ b ∈ Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E),
        (φ.codRestrict (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) h).toRingHom.Etale := by
  obtain ⟨hfg, hCO, hloc⟩ := id hC
  let ψ : B →ₐ[k] C := φ.codRestrict C hφC
  letI : Algebra B C := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq (fun c => (ψ.commutes c).symm)
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : Algebra.FiniteType B C := Algebra.FiniteType.of_restrictScalars_finiteType k B C
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Algebra.FinitePresentation B C := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO).IsPrime := Foliation.AllRanks.Global.Assembly.centreOnSubalgebra_isPrime O₁ C hCO
  letI : Algebra C O₁ := (Subalgebra.inclusion hCO).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime O₁ (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO) := Foliation.AllRanks.Global.Assembly.isLocalizationAtPrime_of_coe_eq_localizationSet C O₁ (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO) hCO hloc
  letI : Algebra B O₁ := (φ.codRestrict O₁ hφO).toRingHom.toAlgebra
  haveI : IsScalarTower B C O₁ := IsScalarTower.of_algebraMap_eq (fun b => Subtype.ext rfl)
  haveI : Algebra.FormallyEtale B O₁ := hfe
  let e : O₁ ≃ₐ[B] Localization.AtPrime (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO) :=
    (IsLocalization.algEquiv (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO).primeCompl O₁ (Localization.AtPrime (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO))).restrictScalars B
  haveI : Algebra.IsEtaleAt B (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO) := Algebra.FormallyEtale.of_equiv e
  obtain ⟨r, hrm, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := B) (Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ C hCO)
  have hr : ¬ IsNonunitIn (O₁ : Set E) (r : E) := by rw [← Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra O₁ C hCO]; exact hrm
  have hr0 : (r : E) ≠ 0 := by
    have h := hr
    simp only [IsNonunitIn, not_or] at h
    exact h.1
  refine ⟨r, hr, fun h => ?_⟩
  have hle : C ≤ Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E) := fun c hc =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ hc)
  letI : Algebra C (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := Foliation.AllRanks.Global.Assembly.isLocalizationAway_awaySubalgebra C r hr0 hle
  letI : Algebra B (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) := (φ.codRestrict _ h).toRingHom.toAlgebra
  haveI : IsScalarTower B C (Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E)) :=
    IsScalarTower.of_algebraMap_eq (fun b => Subtype.ext rfl)
  let e' : Localization.Away r ≃ₐ[B] Foliation.Curves.GaloisCharts.awaySubalgebra k C (r : E) :=
    (IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) _).restrictScalars B
  exact Algebra.Etale.of_equiv e'

theorem algHom_range_fg_of_finiteType (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (φ : B →ₐ[k] E) : φ.range.FG := by
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out (R := k) (A := B)).map φ

theorem exists_common_etale_chart_of_formallyEtale (O₁ : Subalgebra k E) [IsLocalRing O₁] {C0 : Subalgebra k E} (hC0 : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ C0)
    (B₁ : Type u) [CommRing B₁] [Algebra k B₁] [Algebra.FiniteType k B₁] (φ₁ : B₁ →ₐ[k] E)
    (hφ₁ : ∀ b, φ₁ b ∈ O₁) (hfe₁ : (φ₁.codRestrict O₁ hφ₁).toRingHom.FormallyEtale)
    (B₂ : Type u) [CommRing B₂] [Algebra k B₂] [Algebra.FiniteType k B₂] (φ₂ : B₂ →ₐ[k] E)
    (hφ₂ : ∀ b, φ₂ b ∈ O₁) (hfe₂ : (φ₂.codRestrict O₁ hφ₂).toRingHom.FormallyEtale)
    (p₁ : Ideal B₁) (hp₁ : ∀ b, b ∈ p₁ ↔ IsNonunitIn (O₁ : Set E) (φ₁ b))
    (p₂ : Ideal B₂) (hp₂ : ∀ b, b ∈ p₂ ↔ IsNonunitIn (O₁ : Set E) (φ₂ b)) :
    ∃ (C : Subalgebra k E) (a₁ : B₁ →ₐ[k] C) (a₂ : B₂ →ₐ[k] C),
      C.FG ∧ (∀ b, ((a₁ b : C) : E) = φ₁ b) ∧ (∀ b, ((a₂ b : C) : E) = φ₂ b) ∧
      a₁.toRingHom.Etale ∧ a₂.toRingHom.Etale ∧
      ∃ m : Ideal C, m.IsPrime ∧ m.comap a₁ = p₁ ∧ m.comap a₂ = p₂ := by
  obtain ⟨hC0fg, hC0O, -⟩ := id hC0
  have hr₁O : φ₁.range ≤ O₁ := by rintro _ ⟨b, rfl⟩; exact hφ₁ b
  have hr₂O : φ₂.range ≤ O₁ := by rintro _ ⟨b, rfl⟩; exact hφ₂ b
  have hP0 : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ (C0 ⊔ φ₁.range ⊔ φ₂.range) :=
    Foliation.AllRanks.Global.Assembly.isFGWithLocalizationAtCentre_of_le O₁ hC0 (le_sup_left.trans le_sup_left)
      ((hC0fg.sup (Foliation.AllRanks.Global.Assembly.algHom_range_fg_of_finiteType B₁ φ₁)).sup (Foliation.AllRanks.Global.Assembly.algHom_range_fg_of_finiteType B₂ φ₂)) (sup_le (sup_le hC0O hr₁O) hr₂O)
  have hm₁ : ∀ b, φ₁ b ∈ C0 ⊔ φ₁.range ⊔ φ₂.range := fun b =>
    (le_sup_right.trans le_sup_left : φ₁.range ≤ _) ⟨b, rfl⟩
  have hm₂ : ∀ b, φ₂ b ∈ C0 ⊔ φ₁.range ⊔ φ₂.range := fun b =>
    (le_sup_right : φ₂.range ≤ _) ⟨b, rfl⟩
  obtain ⟨r₁, hr₁, het₁⟩ := Foliation.AllRanks.Global.Assembly.exists_awaySubalgebra_etale_of_formallyEtale O₁ hP0 B₁ φ₁ hm₁ hφ₁ hfe₁
  obtain ⟨hP1, hle01, -⟩ := Foliation.AllRanks.Global.Assembly.isFGWithLocalizationAtCentre_awaySubalgebra_and_etale O₁ hP0 r₁ hr₁
  have hm₁' : ∀ b, φ₁ b ∈ Foliation.Curves.GaloisCharts.awaySubalgebra k (C0 ⊔ φ₁.range ⊔ φ₂.range) (r₁ : E) := fun b => hle01 (hm₁ b)
  have hm₂' : ∀ b, φ₂ b ∈ Foliation.Curves.GaloisCharts.awaySubalgebra k (C0 ⊔ φ₁.range ⊔ φ₂.range) (r₁ : E) := fun b => hle01 (hm₂ b)
  obtain ⟨r₂, hr₂, het₂⟩ := Foliation.AllRanks.Global.Assembly.exists_awaySubalgebra_etale_of_formallyEtale O₁ hP1 B₂ φ₂ hm₂' hφ₂ hfe₂
  obtain ⟨hP2, hle12, het12⟩ := Foliation.AllRanks.Global.Assembly.isFGWithLocalizationAtCentre_awaySubalgebra_and_etale O₁ hP1 r₂ hr₂
  obtain ⟨hC2fg, hC2O, -⟩ := id hP2
  refine ⟨_, φ₁.codRestrict _ (fun b => hle12 (hm₁' b)), φ₂.codRestrict _ (fun b => hle12 (hm₂' b)),
    hC2fg, fun b => rfl, fun b => rfl, ?_, het₂ _, Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ _ hC2O, Foliation.AllRanks.Global.Assembly.centreOnSubalgebra_isPrime O₁ _ hC2O, ?_, ?_⟩
  · have h := RingHom.Etale.stableUnderComposition _ _ (het₁ hm₁') het12
    convert h using 1
    ext b
    rfl
  · ext b
    rw [Ideal.mem_comap, Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra, hp₁]
    rfl
  · ext b
    rw [Ideal.mem_comap, Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra, hp₂]
    rfl

end Alg

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Foliation.AllRanks.Global.Assembly

theorem overlapCommonEtaleChart : OverlapCommonEtaleChart.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K hKE F sX s1 AX π A1 _hTop hA1 _hdom A f L hTC A' f' L' hTC' hKC
    hD hf hD' hf' Bq _hBq1 _hBq2 _hBq3 hBqfg _hBqsm _hBqK hBqloc Bq' _hBq'1 _hBq'2 _hBq'3 hBq'fg _hBq'sm
    _hBq'K hBq'loc p p' hp hp' O O' hO hO' hres
  haveI := hp
  haveI := hp'
  haveI : Algebra.FiniteType k Bq := (Subalgebra.fg_iff_finiteType Bq).1 hBqfg
  haveI : Algebra.FiniteType k Bq' := (Subalgebra.fg_iff_finiteType Bq').1 hBq'fg
  obtain ⟨D2, hD2, f2, hD2ic, hD2K, hf2, hσ2, O₁, hO₁, O₂, _hO₂, h₁, h₂, hfe₁, hfe₂, hdom₁, hdom₂, σ, hσ⟩ :=
    commonKummerRefinement_of_same_trace R hR P hP k E K hKE F sX s1 AX π A1 hA1 A f L hTC A' f' L' hTC' hKC hD hf hD' hf'
      O (hBqloc O ⟨p, hp, hO⟩) O' (hBq'loc O' ⟨p', hp', hO'⟩) hres
  obtain ⟨n, Eqs, r, x, hEq, hiff, -⟩ := resolvedLocalRingsSmoothStableCover_holds R hR P hP k E K hKE D2 hD2 hD2ic hD2K f2 hf2 hσ2
  obtain ⟨q, Q, hQ, hO₁Q⟩ := (hiff O₁).1 hO₁
  haveI := hQ

  have hEO : Eqs q ≤ O₁ := by
    intro a ha
    have : a ∈ (O₁ : Set E) := by
      rw [hO₁Q]
      exact ⟨⟨a, ha⟩, 1, Q.ne_top_iff_one.1 hQ.ne_top, by simp⟩
    exact this
  haveI : IsLocalRing O₁ := by
    letI : Algebra (Eqs q) O₁ := (Subalgebra.inclusion hEO).toRingHom.toAlgebra
    haveI := Foliation.AllRanks.Global.Assembly.isLocalizationAtPrime_of_coe_eq_localizationSet (Eqs q) O₁ Q hEO hO₁Q
    exact IsLocalization.AtPrime.isLocalRing O₁ Q
  have hcen : Foliation.AllRanks.Global.Assembly.centreOnSubalgebra O₁ (Eqs q) hEO = Q := by
    ext b
    rw [Foliation.AllRanks.Global.Assembly.mem_centreOnSubalgebra, Foliation.Curves.GaloisCharts.mem_ideal_iff_isNonunitIn_localizationSet (Eqs q) Q b, ← hO₁Q]
  have hPc : Foliation.AllRanks.Global.Assembly.IsFGWithLocalizationAtCentre O₁ (Eqs q) := ⟨(hEq q).2.1, hEO, by rw [hcen]; exact hO₁Q⟩

  have hBqO : Bq ≤ O := fun b hb => by
    have : b ∈ (O : Set E) := by
      rw [hO]
      exact ⟨⟨b, hb⟩, 1, p.ne_top_iff_one.1 hp.ne_top, by simp⟩
    exact this
  have hBq'O : Bq' ≤ O' := fun b hb => by
    have : b ∈ (O' : Set E) := by
      rw [hO']
      exact ⟨⟨b, hb⟩, 1, p'.ne_top_iff_one.1 hp'.ne_top, by simp⟩
    exact this
  have hfeBq : (Subalgebra.inclusion hBqO).toRingHom.FormallyEtale := by
    letI : Algebra Bq O := (Subalgebra.inclusion hBqO).toRingHom.toAlgebra
    haveI := Foliation.AllRanks.Global.Assembly.isLocalizationAtPrime_of_coe_eq_localizationSet Bq O p hBqO hO
    exact Algebra.FormallyEtale.of_isLocalization p.primeCompl
  have hfeBq' : (Subalgebra.inclusion hBq'O).toRingHom.FormallyEtale := by
    letI : Algebra Bq' O' := (Subalgebra.inclusion hBq'O).toRingHom.toAlgebra
    haveI := Foliation.AllRanks.Global.Assembly.isLocalizationAtPrime_of_coe_eq_localizationSet Bq' O' p' hBq'O hO'
    exact Algebra.FormallyEtale.of_isLocalization p'.primeCompl

  have hφ₁ : ∀ b, Bq.val b ∈ O₁ := fun b => h₁ (hBqO b.2)
  have hfe₁' : (Bq.val.codRestrict O₁ hφ₁).toRingHom.FormallyEtale := by
    have := RingHom.FormallyEtale.comp hfeBq hfe₁
    convert this using 1
    ext b
    rfl
  have hp₁ : ∀ b : Bq, b ∈ p ↔ IsNonunitIn (O₁ : Set E) (Bq.val b) := fun b => by
    rw [Foliation.Curves.GaloisCharts.mem_ideal_iff_isNonunitIn_localizationSet Bq p b, ← hO]
    exact hdom₁.2 _ (hBqO b.2)

  let τ : E →ₐ[k] E := (σ.symm : E ≃ₐ[K] E).toAlgHom.restrictScalars k
  let φ₂ : Bq' →ₐ[k] E := τ.comp Bq'.val
  have hφ₂v : ∀ b, φ₂ b = σ.symm (b : E) := fun b => rfl
  have hφ₂ : ∀ b, φ₂ b ∈ O₁ := fun b =>
    (hσ _).2 (by rw [hφ₂v, AlgEquiv.apply_symm_apply]; exact h₂ (hBq'O b.2))
  let ρ : O₂ →+* O₁ :=
    { toFun := fun z => ⟨σ.symm z, (hσ _).2 (by rw [AlgEquiv.apply_symm_apply]; exact z.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hρ : Function.Bijective ρ :=
    ⟨fun a b h => Subtype.ext (σ.symm.injective (congrArg Subtype.val h)),
      fun w => ⟨⟨σ w, (hσ w).1 w.2⟩, Subtype.ext (σ.symm_apply_apply w)⟩⟩
  have hρe : ρ.FormallyEtale :=
    @Algebra.Etale.formallyEtale _ _ _ _ ρ.toAlgebra (RingHom.Etale.of_bijective hρ)
  have hfe₂' : (φ₂.codRestrict O₁ hφ₂).toRingHom.FormallyEtale := by
    have := RingHom.FormallyEtale.comp (RingHom.FormallyEtale.comp hfeBq' hfe₂) hρe
    convert this using 1
    ext b
    rfl
  have hnu : ∀ y : E, IsNonunitIn (O₂ : Set E) y ↔ IsNonunitIn (O₁ : Set E) (σ.symm y) := fun y => by
    have h0 : σ.symm y = 0 ↔ y = 0 := by
      constructor
      · intro h; simpa using congrArg σ h
      · intro h; simp [h]
    have h1 : (σ.symm y)⁻¹ ∈ O₁ ↔ y⁻¹ ∈ O₂ := by
      rw [← map_inv₀, hσ, AlgEquiv.apply_symm_apply]
    simp only [IsNonunitIn, SetLike.mem_coe, h0, h1]
  have hp₂ : ∀ b : Bq', b ∈ p' ↔ IsNonunitIn (O₁ : Set E) (φ₂ b) := fun b => by
    rw [Foliation.Curves.GaloisCharts.mem_ideal_iff_isNonunitIn_localizationSet Bq' p' b, ← hO', hdom₂.2 _ (hBq'O b.2), hnu, hφ₂v]
  obtain ⟨C, a₁, a₂, hCfg, hv₁, hv₂, he₁, he₂, m, hm, hc₁, hc₂⟩ :=
    Foliation.AllRanks.Global.Assembly.exists_common_etale_chart_of_formallyEtale O₁ hPc Bq Bq.val hφ₁ hfe₁' Bq' φ₂ hφ₂ hfe₂' p hp₁ p' hp₂
  exact ⟨C, σ.symm, a₁, a₂, hCfg, hv₁, hv₂, he₁, he₂, m, hm, hc₁, hc₂⟩

end Foliation.AllRanks.Global.Assembly
