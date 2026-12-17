import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogStratifiedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart hiding isUnitIn_div isUnitIn_inv isUnitIn_mono isUnitIn_mul isUnitIn_one isUnitIn_pow isUnitIn_zpow ord_eq_of_isUnitIn_div_zpow

universe u

section
variable (k : Type u) [CommRing k]

theorem exists_stratum_face_of_logStratifiedSpace (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K), LogStratifiedSpace πb V →
    ∀ R ∈ V, ∀ m ∈ boundaryMonoid (πb) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (πb) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (πb) R, (η ≤ ξ ↔ ord (πb) ξ m = 0) := by
  intro K _ _ _ πb V hGS R hR m hm
  obtain ⟨hVv, hπI, hgood, -, -⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (πb) := hπI
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, hL⟩ := exists_unit_monomialsAreChartMonomialsUpToUnits hGS hA hRA hAV ⟨S, hSf, hSA, hS⟩ hR C
  obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hπR : πb R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ R := fun b hb => (monomial_mem_boundaryMonoid hπR C hb).1.1
  obtain ⟨a, haQ, hma⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial C hm
  have hea0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero C.e a
  let F : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ ∃ n : ℕ, ∃ c ∈ C.Q, n • a = b + c}
      add_mem' := by
        rintro b1 b2 ⟨hb1, n1, c1, hc1, e1⟩ ⟨hb2, n2, c2, hc2, e2⟩
        exact ⟨C.Q.add_mem hb1 hb2, n1 + n2, c1 + c2, C.Q.add_mem hc1 hc2, by rw [add_smul, e1, e2]; abel⟩
      zero_mem' := ⟨C.Q.zero_mem, 0, 0, C.Q.zero_mem, by simp⟩ }
  have hFle : F ≤ C.Q := fun b hb => hb.1
  have hFface : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ F → b ∈ F := by
    rintro b hb b' hb' ⟨-, n, c, hc, e⟩
    exact ⟨hb, n, b' + c, C.Q.add_mem hb' hc, by rw [e]; abel⟩
  have haF : a ∈ F := ⟨haQ, 1, 0, C.Q.zero_mem, by simp⟩
  obtain ⟨η, hηR, hηFu, hηchar⟩ := exists_spec_point_of_face hGS hR C F hFle hFface
  have hηV : η ∈ V ∧ R ≤ η := (hV.gen hVv hR).mp hηR
  have hR0 : ∀ b ∈ C.Q, IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) → b ∈ F := by
    intro b hb hbU
    by_cases hb0 : b = 0
    · rw [hb0]; exact F.zero_mem
    · exfalso
      have h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ nonUnitsIn R := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
      exact h1.2 hbU
  have hηF : ∀ b ∈ C.Q, (IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) ↔ b ∈ F) := by
    intro b hb; constructor
    · intro hU; by_contra hbF
      exact ((hηchar η hηR).mpr le_rfl) b hb hbF hU
    · intro hbF; exact hηFu b hbF
  have hmη : IsUnitIn η m := isUnitIn_of_isUnitIn_div hea0 (isUnitIn_of_le hηV.2 hma) ((hηF a haQ).mpr haF)
  let E : Set K := {x | ∃ b ∈ C.Q, b ∉ F ∧ x = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b}
  have hEη : E ⊆ η := by rintro x ⟨b, hb, -, rfl⟩; exact hηV.2 (hQR b hb)
  have hEsub : E ⊆ nonUnitsIn η ∩ boundaryMonoid (πb) η := by
    rintro x ⟨b, hb, hbF, rfl⟩
    refine ⟨⟨hηV.2 (hQR b hb), fun hU => hbF ((hηF b hb).mp hU)⟩, ?_⟩
    exact mem_boundaryMonoid_of_le hI hVv hπI hR hηV.1 hηV.2 (monomial_mem_boundaryMonoid hπR C hb).1
  have hrad : nonUnitsIn η ⊆ radicalIn η E := by
    intro x hx
    by_contra hxr
    have hxJ : (⟨x, hx.1⟩ : η) ∉ (Ideal.span {z : η | (z : K) ∈ E}).radical :=
      fun h => hxr ((mem_radicalIn_iff_mem_radical_span hEη _).mpr h)
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxJ
    push Not at hxJ
    obtain ⟨P, ⟨hJP, hP⟩, hxP⟩ := hxJ
    have hη' : localizationAt η P ∈ spec η := ⟨P, hP, rfl⟩
    have hη'R : localizationAt η P ∈ spec R := hB.trans hηR hη'
    have hle : localizationAt η P ≤ η := (hηchar _ hη'R).mp (by
      intro b hb hbF hU
      have hz : (⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b, hEη ⟨b, hb, hbF, rfl⟩⟩ : η) ∈ P :=
        hJP (Ideal.subset_span ⟨b, hb, hbF, rfl⟩)
      exact (AwayLocalization.isUnitIn_localizationAt_iff hP ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b, hEη ⟨b, hb, hbF, rfl⟩⟩).mp hU hz)
    have hxU : IsUnitIn (localizationAt η P) x := (AwayLocalization.isUnitIn_localizationAt_iff hP ⟨x, hx.1⟩).mpr hxP
    exact hx.2 (isUnitIn_of_le hle hxU)
  have hst : IsStratum (πb) η := ⟨hgood η hηV.1, fun x hx => radicalIn_subset_of_subset hEsub (hrad hx)⟩
  refine ⟨η, hηV.1, hηV.2, hst, hmη, ?_⟩
  rintro ξ ⟨hξV, hRξ, hξC⟩
  have hmξ : m ∈ boundaryMonoid (πb) ξ := mem_boundaryMonoid_of_le hI hVv hπI hR hξV hRξ hm
  constructor
  · intro hηξ; exact ord_eq_zero_of_isUnitIn (isUnitIn_of_le hηξ hmη)
  · intro h0
    have hmU : IsUnitIn ξ m := isUnitIn_of_ord_eq_zero hξC hmξ h0
    have heaξ : IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) := by
      have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_div hmU (isUnitIn_of_le hRξ hma)
      have e1 : m / (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a := by field_simp [hmU.2.1]
      rwa [e1] at h1
    let Gf : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one ξ⟩ }
    have hGface : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Gf → b ∈ Gf := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add] at hU
      exact ⟨hb, isUnitIn_of_mul_left (hRξ (hQR b hb)) (hRξ (hQR b' hb')) hU⟩
    have hFG : ∀ b ∈ F, b ∈ Gf := by
      rintro b ⟨hb, n, c, hc, e⟩
      have h1 : IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (n • a)) := by rw [monomial_nsmul]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_pow heaξ n
      rw [e] at h1
      exact hGface b hb c hc ⟨C.Q.add_mem hb hc, h1⟩
    obtain ⟨ηG, hηGR, -, hGchar⟩ := exists_spec_point_of_face hGS hR C Gf (fun b hb => hb.1) hGface
    have hξR : ξ ∈ spec R := (hV.gen hVv hR).mpr ⟨hξV, hRξ⟩
    have hξηG : ξ ≤ ηG := (hGchar ξ hξR).mp (fun b hb hbG hU => hbG ⟨hb, hU⟩)
    have hηηG : η ≤ ηG := (hGchar η hηR).mp (fun b hb hbG hU => hbG (hFG b ((hηF b hb).mp hU)))
    have hGnU : ∀ b ∈ C.Q, b ∉ Gf → ¬ IsUnitIn ηG (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) := (hGchar ηG hηGR).mpr le_rfl
    have hξA' : ξ ∈ spec (away A s) := hV.chart_mem hVv hA'V hξV (le_trans hA'R hRξ)
    have hPtξ : IsChartPoint ξ := ⟨away A s, hAc, hξA'⟩
    have hmono : ∀ y ∈ nonUnitsIn ξ ∩ boundaryMonoid (πb) ξ, y ∈ nonUnitsIn ηG := by
      rintro y ⟨hyN, hyM⟩
      obtain ⟨b, hb, hu⟩ := hL ξ hξV hRξ y hyM
      have hbG : b ∉ Gf := fun h => hyN.2 (isUnitIn_of_isUnitIn_div (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero C.e b) hu h.2)
      refine ⟨hξηG hyN.1, fun hyU => hGnU b hb hbG ?_⟩
      have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_div hyU (isUnitIn_of_le hξηG hu)
      have e1 : y / (y / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b := by field_simp [hyU.2.1]
      rwa [e1] at h1
    have hηGξ : ηG ≤ ξ := by
      have hηGs : ηG ∈ spec ξ := hB.mid hηGR hRξ hξηG
      obtain ⟨hLηG, -, hloc⟩ := hB.spec_iff.mp hηGs
      intro z hz
      obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc z hz
      have hb'ξ : IsUnitIn ξ b' := by
        by_contra hn
        obtain ⟨-, n, hn'⟩ := hξC.1.2 ⟨hb', hn⟩
        have h2 : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid (πb) ξ) ⊆ nonUnitsIn ηG := by
          intro w hw
          rw [← hB.nonU_add hLηG]
          exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.spanIn_subset_of_le hξηG _ (spanIn_mono hmono hw)
        exact (h2 hn').2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_pow hb'U n)
      rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
    exact le_trans hηηG hηGξ

theorem stratum_eq_of_components_eq_of_logStratifiedSpace (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hKr : KrullDomainProperty k) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K), LogStratifiedSpace πb V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (πb) η → IsStratum (πb) η' →
      components V (πb) η = components V (πb) η' → η = η' := by
  intro K _ _ _ πb V hGS R hR η hηV η' hη'V hRη hRη' hst hst' hcomps
  obtain ⟨hVv, hπI, hgood, -, -⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (πb) := hπI
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, hL⟩ := exists_unit_monomialsAreChartMonomialsUpToUnits hGS hA hRA hAV ⟨S, hSf, hSA, hS⟩ hR C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hπR : πb R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ R := fun b hb => (monomial_mem_boundaryMonoid hπR C hb).1.1
  have hchar : ∀ ζ ∈ V, R ≤ ζ → IsStratum (πb) ζ → ∀ R' ∈ spec R,
      (∀ b ∈ C.Q, ¬ IsUnitIn ζ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)) → R' ≤ ζ := by
    intro ζ hζV hRζ hstζ R' hR' hR'P
    let Fz : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ IsUnitIn ζ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one ζ⟩ }
    have hFz : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fz → b ∈ Fz := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add] at hU
      exact ⟨hb, isUnitIn_of_mul_left (hRζ (hQR b hb)) (hRζ (hQR b' hb')) hU⟩
    obtain ⟨ηF, hηFR, -, hFchar⟩ := exists_spec_point_of_face hGS hR C Fz (fun b hb => hb.1) hFz
    have hζR : ζ ∈ spec R := (hV.gen hVv hR).mpr ⟨hζV, hRζ⟩
    have hζηF : ζ ≤ ηF := (hFchar ζ hζR).mp (fun b hb hbF hU => hbF ⟨hb, hU⟩)
    have hR'ηF : R' ≤ ηF := (hFchar R' hR').mp (fun b hb hbF hU => hR'P b hb (fun h => hbF ⟨hb, h⟩) hU)
    have hηFζ : ηF ≤ ζ := le_of_isStratum_of_not_isUnitIn hB hV hVv hL hA'V hζV (le_trans hA'R hRζ) hRζ hstζ
      (hB.mid hηFR hRζ hζηF) (fun b hb h => (hFchar ηF hηFR).mpr le_rfl b hb (fun hF => h hF.2))
    exact le_trans hR'ηF hηFζ
  have key : ∀ ζ ∈ V, ∀ ζ' ∈ V, R ≤ ζ → R ≤ ζ' → IsStratum (πb) ζ' →
      components V (πb) ζ = components V (πb) ζ' → ζ ≤ ζ' := by
    intro ζ hζV ζ' hζ'V hRζ hRζ' hstζ' hc
    apply hchar ζ' hζ'V hRζ' hstζ' ζ ((hV.gen hVv hR).mpr ⟨hζV, hRζ⟩)
    intro b hb hb' hbU
    have hbM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ boundaryMonoid (πb) ζ' :=
      mem_boundaryMonoid_of_le hI hVv hπI hR hζ'V hRζ' (monomial_mem_boundaryMonoid hπR C hb).1
    obtain ⟨ξ, hξc, hξU⟩ := exists_component_not_isUnitIn hB hV hI hKr hGS hζ'V hbM hb'
    rw [← hc] at hξc
    exact hξU (isUnitIn_of_le hξc.2.1 hbU)
  exact le_antisymm (key η hηV η' hη'V hRη hRη' hst' hcomps) (key η' hη'V η hηV hRη' hRη hst hcomps.symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace
