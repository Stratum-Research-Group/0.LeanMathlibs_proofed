import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraUnitsAndPullback
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryValuations
universe u

section
variable (k : Type u) [Field k]

theorem exists_stratum_isUnitIn_le_iff_ord_eq_zero (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hCF : LogCharts.LogChartFaceIsUnitFace k) (hFP : FaceRadicalIsPrime k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) := by
  intro K _ _ X π₀ V hGS R hR m hm
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (localizationAway A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : localizationAway A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1.1
  obtain ⟨a, haQ, hma⟩ := hMonomialDivisorEqUnitMulMonomial K (pullback X π₀) R hPtR C m hm
  have hea0 := laurentMonomial_ne_zero C.e a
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
  obtain ⟨η, hηR, hηchar⟩ := hFP K (pullback X π₀) R hPtR C F hFle hFface
  have hηV : η ∈ V ∧ R ≤ η := (hV.gen hVv hR).mp hηR
  have hR0 : ∀ b ∈ C.Q, IsUnitIn R (LogCharts.laurentMonomial C.e b) → b ∈ F := by
    intro b hb hbU
    by_cases hb0 : b = 0
    · rw [hb0]; exact F.zero_mem
    · exfalso
      have h1 : LogCharts.laurentMonomial C.e b ∈ nonUnitsIn R := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
      exact h1.2 hbU
  obtain ⟨R', hR'A', hRR', hR'F⟩ :=
    hCF K (pullback X π₀) (localizationAway A s) C.r C.c C.d C.e C.Q F C.y C.W a₀ hL hFle hFface R hRA' hR0
  have hR'R : R' ∈ spec R := hB.mid hR'A' hA'R hRR'
  have hR'η : R' ≤ η := (hηchar R' hR'R).mp (fun b hb hbF hU => hbF ((hR'F b hb).mp hU))
  have hηF : ∀ b ∈ C.Q, (IsUnitIn η (LogCharts.laurentMonomial C.e b) ↔ b ∈ F) := by
    intro b hb; constructor
    · intro hU; by_contra hbF
      exact ((hηchar η hηR).mpr le_rfl) b hb hbF hU
    · intro hbF; exact isUnitIn_of_le hR'η ((hR'F b hb).mpr hbF)
  have hmη : IsUnitIn η m := isUnitIn_of_isUnitIn_div_of_isUnitIn hea0 (isUnitIn_of_le hηV.2 hma) ((hηF a haQ).mpr haF)
  let E : Set K := {x | ∃ b ∈ C.Q, b ∉ F ∧ x = LogCharts.laurentMonomial C.e b}
  have hEη : E ⊆ η := by rintro x ⟨b, hb, -, rfl⟩; exact hηV.2 (hQR b hb)
  have hEsub : E ⊆ nonUnitsIn η ∩ monomials (pullback X π₀) η := by
    rintro x ⟨b, hb, hbF, rfl⟩
    refine ⟨⟨hηV.2 (hQR b hb), fun hU => hbF ((hηF b hb).mp hU)⟩, ?_⟩
    exact mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hηV.1 hηV.2 (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1
  have hrad : nonUnitsIn η ⊆ radicalIn η E := by
    intro x hx
    by_contra hxr
    have hxJ : (⟨x, hx.1⟩ : η) ∉ (Ideal.span {z : η | (z : K) ∈ E}).radical :=
      fun h => hxr ((mem_radicalIn_iff hEη _).mpr h)
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hxJ
    push Not at hxJ
    obtain ⟨P, ⟨hJP, hP⟩, hxP⟩ := hxJ
    have hη' : localizationAt η P ∈ spec η := ⟨P, hP, rfl⟩
    have hη'R : localizationAt η P ∈ spec R := hB.trans hηR hη'
    have hle : localizationAt η P ≤ η := (hηchar _ hη'R).mp (by
      intro b hb hbF hU
      have hz : (⟨LogCharts.laurentMonomial C.e b, hEη ⟨b, hb, hbF, rfl⟩⟩ : η) ∈ P :=
        hJP (Ideal.subset_span ⟨b, hb, hbF, rfl⟩)
      exact (AffineChartLocalization.isUnitIn_localizationAt_iff hP ⟨LogCharts.laurentMonomial C.e b, hEη ⟨b, hb, hbF, rfl⟩⟩).mp hU hz)
    have hxU : IsUnitIn (localizationAt η P) x := (AffineChartLocalization.isUnitIn_localizationAt_iff hP ⟨x, hx.1⟩).mpr hxP
    exact hx.2 (isUnitIn_of_le hle hxU)
  have hst : IsStratum (pullback X π₀) η := ⟨hgood η hηV.1, fun x hx => radicalIn_mono hEsub (hrad hx)⟩
  refine ⟨η, hηV.1, hηV.2, hst, hmη, ?_⟩
  rintro ξ ⟨hξV, hRξ, hξC⟩
  have hmξ : m ∈ monomials (pullback X π₀) ξ := mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξV hRξ hm
  constructor
  · intro hηξ; exact ord_eq_zero_of_isUnitIn (isUnitIn_of_le hηξ hmη)
  · intro h0
    have hmU : IsUnitIn ξ m := isUnitIn_of_ord_eq_zero hξC hmξ h0
    have heaξ : IsUnitIn ξ (LogCharts.laurentMonomial C.e a) := by
      have h1 := isUnitIn_div hmU (isUnitIn_of_le hRξ hma)
      have e1 : m / (m / LogCharts.laurentMonomial C.e a) = LogCharts.laurentMonomial C.e a := by field_simp [hmU.2.1]
      rwa [e1] at h1
    let Gf : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ (LogCharts.laurentMonomial C.e b)}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by rw [laurentMonomial_add]; exact isUnitIn_mul u1 u2⟩
        zero_mem' := ⟨C.Q.zero_mem, by rw [laurentMonomial_zero]; exact isUnitIn_one ξ⟩ }
    have hGface : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Gf → b ∈ Gf := by
      rintro b hb b' hb' ⟨-, hU⟩
      rw [laurentMonomial_add] at hU
      exact ⟨hb, isUnitIn_of_mul_left (hRξ (hQR b hb)) (hRξ (hQR b' hb')) hU⟩
    have hFG : ∀ b ∈ F, b ∈ Gf := by
      rintro b ⟨hb, n, c, hc, e⟩
      have h1 : IsUnitIn ξ (LogCharts.laurentMonomial C.e (n • a)) := by rw [laurentMonomial_nsmul]; exact isUnitIn_pow heaξ n
      rw [e] at h1
      exact hGface b hb c hc ⟨C.Q.add_mem hb hc, h1⟩
    obtain ⟨ηG, hηGR, hGchar⟩ := hFP K (pullback X π₀) R hPtR C Gf (fun b hb => hb.1) hGface
    have hξR : ξ ∈ spec R := (hV.gen hVv hR).mpr ⟨hξV, hRξ⟩
    have hξηG : ξ ≤ ηG := (hGchar ξ hξR).mp (fun b hb hbG hU => hbG ⟨hb, hU⟩)
    have hηηG : η ≤ ηG := (hGchar η hηR).mp (fun b hb hbG hU => hbG (hFG b ((hηF b hb).mp hU)))
    have hGnU : ∀ b ∈ C.Q, b ∉ Gf → ¬ IsUnitIn ηG (LogCharts.laurentMonomial C.e b) := (hGchar ηG hηGR).mpr le_rfl
    have hξA' : ξ ∈ spec (localizationAway A s) := hV.chart_mem hVv hA'V hξV (le_trans hA'R hRξ)
    have hPtξ : IsPoint ξ := ⟨localizationAway A s, hAc, hξA'⟩
    obtain ⟨Cξ, φ, -, hCQ, -, hφU, -⟩ := hCG K (pullback X π₀) (localizationAway A s) C.r C.c C.d C.e C.Q C.y C.W a₀ hL ξ hξA'
    have hmono : ∀ y ∈ nonUnitsIn ξ ∩ monomials (pullback X π₀) ξ, y ∈ nonUnitsIn ηG := by
      rintro y ⟨hyN, hyM⟩
      obtain ⟨b', hb', hyb⟩ := hMonomialDivisorEqUnitMulMonomial K (pullback X π₀) ξ hPtξ Cξ y hyM
      rw [hCQ] at hb'
      obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
      have hu : IsUnitIn ξ (y / LogCharts.laurentMonomial C.e b) :=
        isUnitIn_div_of_isUnitIn_div_of_isUnitIn_div (laurentMonomial_ne_zero Cξ.e (φ b)) (laurentMonomial_ne_zero C.e b) hyb (hφU b)
      have hbG : b ∉ Gf := fun h => hyN.2 (isUnitIn_of_isUnitIn_div_of_isUnitIn (laurentMonomial_ne_zero C.e b) hu h.2)
      refine ⟨hξηG hyN.1, fun hyU => hGnU b hb hbG ?_⟩
      have h1 := isUnitIn_div hyU (isUnitIn_of_le hξηG hu)
      have e1 : y / (y / LogCharts.laurentMonomial C.e b) = LogCharts.laurentMonomial C.e b := by field_simp [hyU.2.1]
      rwa [e1] at h1
    have hηGξ : ηG ≤ ξ := by
      have hηGs : ηG ∈ spec ξ := hB.mid hηGR hRξ hξηG
      obtain ⟨hLηG, -, hloc⟩ := hB.spec_iff.mp hηGs
      intro z hz
      obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc z hz
      have hb'ξ : IsUnitIn ξ b' := by
        by_contra hn
        obtain ⟨-, n, hn'⟩ := hξC.1.2 ⟨hb', hn⟩
        have h2 : spanIn ξ (nonUnitsIn ξ ∩ monomials (pullback X π₀) ξ) ⊆ nonUnitsIn ηG := by
          intro w hw
          rw [← hB.nonU_add hLηG]
          exact spanIn_mono_subalgebra hξηG _ (spanIn_mono hmono hw)
        exact (h2 hn').2 (isUnitIn_pow hb'U n)
      rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2
    exact le_trans hηηG hηGξ
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
