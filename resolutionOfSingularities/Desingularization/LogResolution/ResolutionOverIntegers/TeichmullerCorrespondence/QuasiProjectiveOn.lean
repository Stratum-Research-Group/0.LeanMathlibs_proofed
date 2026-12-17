import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.OpenModelSpanPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsQuasiProjectiveOn {j : ℕ} (G : TorusGrading k K j) (Y : PointSpace k K) : Prop :=
  ∃ T : Set K, T.Finite ∧ (∀ t ∈ T, t ≠ 0 ∧ IsHomogeneous G t ∧ ∃ B, IsNormalAffineChart B ∧ G.IsHomogeneous B ∧
    spec B = {R | R ∈ Y ∧ ∀ t' ∈ T, t' / t ∈ R}) ∧ ∀ R ∈ Y, ∃ t ∈ T, ∀ t' ∈ T, t' / t ∈ R

theorem mem_iUnion_image_pow_succ_mul_iff {ι : Type*} (s : ι → K) (S : ι → Set K) (N : ℕ) {x : K} :
    x ∈ (⋃ i, (fun f => s i ^ (N + 1) * f) '' S i) ↔ ∃ i, ∃ f ∈ S i, s i ^ (N + 1) * f = x := by
  simp [Set.mem_iUnion, Set.mem_image]

theorem forall_mem_iUnion_image_pow_succ_mul_iff {ι : Type*} (s : ι → K) (S : ι → Set K) (N : ℕ) (P : K → Prop) :
    (∀ t ∈ (⋃ i, (fun f => s i ^ (N + 1) * f) '' S i), P t) ↔ ∀ l, ∀ g ∈ S l, P (s l ^ (N + 1) * g) := by
  constructor
  · intro h l g hg
    exact h _ ((mem_iUnion_image_pow_succ_mul_iff s S N).2 ⟨l, g, hg, rfl⟩)
  · intro h t ht
    obtain ⟨l, g, hg, rfl⟩ := (mem_iUnion_image_pow_succ_mul_iff s S N).1 ht
    exact h l g hg

theorem finite_iUnion_image_pow_succ_mul {ι : Type*} [Finite ι] (s : ι → K) (S : ι → Set K) (N : ℕ) (hSf : ∀ i, (S i).Finite) :
    (⋃ i, (fun f => s i ^ (N + 1) * f) '' S i).Finite :=
  Set.finite_iUnion fun i => (hSf i).image _

variable [FaithfulSMul k K]

theorem isLocalSubalgebra_and_isNormal_of_mem (hB : ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have h := hB.pt ⟨A, hA, hRA⟩
  exact ⟨h.1, h.2.1⟩

theorem isQuasiProjectiveOn_normalizedBlowup (hB : ChartAxioms k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (Q : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J) (hJi : F.G.IsHomogeneousIdeal F.X J) : IsQuasiProjectiveOn F.G (normalizedBlowup F.X J) := by
  classical
  have hsp := fun i => Q.aff i
  choose A hAc hAi hAD using hsp
  have hAX : ∀ i, spec (A i) ⊆ F.X := fun i R hR => by rw [hAD i] at hR; exact hR.1
  have hS := fun i => hId.inv_fin hJ hJi (hAc i) (hAi i) (hAX i)
  choose S hSf hSgen hShom hSne _ using hS
  have hA : ∀ i l, Q.s l / Q.s i ∈ A i := fun i l =>
    hB.mem_local.2 fun R hR => by rw [hAD i] at hR; exact hR.2 l
  have hreg : ∀ i l, ∀ g ∈ S l, ∃ n : ℕ, (Q.s l / Q.s i) ^ n * g ∈ spanIn (A i) (S i) := by
    intro i l g hg
    refine exists_pow_mul_mem_spanIn_of_isGeneratedOn hB hId (hAc i) (hA i l) (div_ne_zero (Q.ne l) (Q.ne i)) ?_ (hSgen i) (hSgen l) hg
    intro R hR
    rw [(hB.away_chart (hAc i) (hA i l) (div_ne_zero (Q.ne l) (Q.ne i))).2] at hR
    obtain ⟨hRi, hU⟩ := hR
    rw [hAD i] at hRi
    rw [hAD l]
    refine ⟨hRi.1, fun x => ?_⟩
    have hx : Q.s x / Q.s l = (Q.s x / Q.s i) * (Q.s l / Q.s i)⁻¹ := by
      rw [inv_div]; field_simp [Q.ne i, Q.ne l]
    rw [hx]
    exact R.mul_mem (hRi.2 x) hU.2.2
  obtain ⟨N, hNN⟩ := exists_uniform_pow_mul_mem_spanIn Q.s A S hSf hA hreg
  obtain ⟨hWv, hWm, -, hWinv⟩ := hN.var F.var hJ
  have hkey : ∀ i, ∀ f ∈ S i, spec (normalizedBlowupChart (A i) (S i) f) =
      {R | R ∈ normalizedBlowup F.X J ∧ ∀ l, ∀ g ∈ S l, Q.s l ^ (N + 1) * g / (Q.s i ^ (N + 1) * f) ∈ R} := by
    intro i f hf
    have hf0 := hSne i f hf
    ext R'
    constructor
    · intro hR'
      have h1 := (hN.charts F.var (hAX i) (hSgen i)).2 ⟨f, hf, hf0, hR'⟩
      have hle : normalizedBlowupChart (A i) (S i) f ≤ R' := (hB.spec_iff.1 hR').2.1
      refine ⟨h1.1, pow_succ_mul_div_mem_of_le Q.s A S N Q.ne hA hNN hf0 h1.2 (fun g hg => hle ?_)⟩
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupBlowupEqBlowupMul.div_mem_normalizedBlowupChart (A i) f hg
    · rintro ⟨hR'W, hrat⟩
      obtain ⟨hloc, hnorm⟩ := isLocalSubalgebra_and_isNormal_of_mem hB hV hWv hR'W
      obtain ⟨R, hRX, hdomR⟩ := hWm.1 R' hR'W
      obtain ⟨a, ha⟩ := Q.cover R hRX
      have hRa : R ∈ spec (A a) := by rw [hAD a]; exact ⟨hRX, ha⟩
      have haR : A a ≤ R' := ((hB.spec_iff.1 hRa).2.1).trans hdomR.1
      obtain ⟨g₀, hg₀, hg₀0, hR'g⟩ := (hN.charts F.var (hAX a) (hSgen a)).1 ⟨hR'W, haR⟩
      have hg₀R : ∀ g ∈ S a, g / g₀ ∈ R' := fun g hg =>
        (hB.spec_iff.1 hR'g).2.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupBlowupEqBlowupMul.div_mem_normalizedBlowupChart (A a) g₀ hg)
      have hdom := le_of_le_of_isUnitIn_div hB Q.s A hAD Q.ne hloc a
      obtain ⟨hiR, hfR⟩ := le_and_div_mem_of_pow_succ_mul_div_mem Q.s A S N Q.ne hSne hA hNN hg₀ haR hg₀R (hdom · haR) hf hrat
      have hle : normalizedBlowupChart (A i) (S i) f ≤ R' := by
        refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.normalization_le_of_le (Algebra.adjoin_le ?_) hnorm
        rintro x (hx | ⟨g, hg, rfl⟩)
        · exact hiR hx
        · exact hfR g hg
      have hsub : spec (normalizedBlowupChart (A i) (S i) f) ⊆ normalizedBlowup F.X J := fun R'' hR'' =>
        ((hN.charts F.var (hAX i) (hSgen i)).2 ⟨f, hf, hf0, hR''⟩).1
      exact hV.chart_mem hWv hsub hR'W hle
  refine ⟨⋃ i, (fun f => Q.s i ^ (N + 1) * f) '' S i, finite_iUnion_image_pow_succ_mul Q.s S N hSf, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, f, hf, rfl⟩ := (mem_iUnion_image_pow_succ_mul_iff Q.s S N).1 ht
    have hf0 := hSne i f hf
    have hbc := hN.blc_chart (hAc i) (hSf i) (s := f)
    refine ⟨mul_ne_zero (pow_ne_zero _ (Q.ne i)) hf0,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties.isHomogeneous_pow (Q.hom i) _) (hShom i f hf),
      normalizedBlowupChart (A i) (S i) f, hbc.1, hbc.2 F.G (hAi i) (hShom i) (hShom i f hf), ?_⟩
    rw [hkey i f hf]
    ext R'
    simp only [Set.mem_ofPred_eq]
    rw [forall_mem_iUnion_image_pow_succ_mul_iff Q.s S N (fun t => t / (Q.s i ^ (N + 1) * f) ∈ R')]
  · intro R' hR'W
    obtain ⟨R, hRX, hdomR⟩ := hWm.1 R' hR'W
    obtain ⟨a, ha⟩ := Q.cover R hRX
    have hRa : R ∈ spec (A a) := by rw [hAD a]; exact ⟨hRX, ha⟩
    have haR : A a ≤ R' := ((hB.spec_iff.1 hRa).2.1).trans hdomR.1
    obtain ⟨g₀, hg₀, -, hR'g⟩ := (hN.charts F.var (hAX a) (hSgen a)).1 ⟨hR'W, haR⟩
    refine ⟨Q.s a ^ (N + 1) * g₀, (mem_iUnion_image_pow_succ_mul_iff Q.s S N).2 ⟨a, g₀, hg₀, rfl⟩, ?_⟩
    rw [forall_mem_iUnion_image_pow_succ_mul_iff Q.s S N (fun t => t / (Q.s a ^ (N + 1) * g₀) ∈ R')]
    rw [hkey a g₀ hg₀] at hR'g
    exact hR'g.2

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel
