import Foliation.Curves.LocalToGlobal.SettingFromModelStages
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Algebra.ValuationCenter
import Foliation.Compat.Algebra.IdealNorm

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels GlobalStep Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

theorem ne_zero_of_isLocalGeneratorAt {k K : Type u} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} (hD : D ≠ 0)
    {B : Subalgebra k K} (hBc : IsAffineChart B) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec B) {l : K}
    (hl : IsLocalGeneratorAt k D R₀ l) : l ≠ 0 := by
  classical
  intro hl0
  obtain ⟨G, hG⟩ := hBc.1
  choose a ha d hd hd0 hdeq using fun g : K => hBc.2.1 (D g)
  set l' : K := ∏ g ∈ G, d g with hl'
  have hl'0 : l' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hd0 g
  have hl'B : l' ∈ B := B.prod_mem fun g _ => hd g
  have hDB : ∀ x ∈ B, l' * D x ∈ B := by
    intro x hx
    rw [← hG] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [hdeq x, hl', ← Finset.mul_prod_erase G d hx]
      have : d x * (∏ g ∈ G.erase x, d g) * (a x / d x) = (∏ g ∈ G.erase x, d g) * a x := by
        field_simp [hd0 x]
      rw [this]
      exact B.mul_mem (B.prod_mem fun g _ => hd g) (ha x)
    | algebraMap c => rw [Derivation.map_algebraMap, mul_zero]; exact B.zero_mem
    | add x y hx hy ihx ihy => rw [map_add, mul_add]; exact B.add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have hx' : x ∈ B := hG ▸ hx
      have hy' : y ∈ B := hG ▸ hy
      rw [show l' * (x * D y) = x * (l' * D y) by ring, show l' * (y * D x) = y * (l' * D x) by ring]
      exact B.add_mem (B.mul_mem hx' ihy) (B.mul_mem hy' ihx)
  obtain ⟨q, hq, rfl⟩ := hR₀
  haveI := hq
  have hDR : ∀ z ∈ Desingularization.LogRegularModels.localizationAt B q, l' * D z ∈ Desingularization.LogRegularModels.localizationAt B q := by
    intro z hz
    have hz' : z ∈ (Desingularization.LogRegularModels.localizationAt B q : Set K) := hz
    rw [coe_localizationAt_eq_fractions] at hz'
    obtain ⟨x, s, hs, rfl⟩ := hz'
    have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem_ideal s hs
    have hsinv : (s : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt B q := inv_mem_localizationAt B q s hs
    have hBl : B ≤ Desingularization.LogRegularModels.localizationAt B q := le_localizationAt B q
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have e : l' * ((s : K)⁻¹ ^ 2 * ((s : K) * D x - x * D s)) =
        (s : K)⁻¹ * (l' * D x) - (x : K) * (s : K)⁻¹ * (s : K)⁻¹ * (l' * D s) := by
      field_simp
    rw [e]
    refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hsinv (hBl (hDB x x.2))) ?_
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hBl x.2) hsinv) hsinv)
      (hBl (hDB s s.2))
  obtain ⟨c, -, hc⟩ := hl.2 l' hDR
  rw [hl0, mul_zero] at hc
  exact hl'0 hc

theorem existsChartGeneratorData : ExistsChartGeneratorData.{u} := by
  classical
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg
  haveI := perfectBaseField_of_charZero k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  have hI := ChartProperties.idealSheafAxioms k
  obtain ⟨hXvar, hpiZ, -, hgenX⟩ := singularLocusClosedByIdeal k K D hD sX AX hX hs
  obtain ⟨⟨hwRW, h1β, Rc, hRcW, hc⟩, hnorm⟩ := hw
  obtain ⟨J, hJ, hJZ, hWeq, hprinc⟩ := hWm

  have hOver : LiesOver W (spaceOfAffineCharts AX) := by
    intro R' hR'
    rw [hWeq] at hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR'
    exact ⟨R, hR, hdom⟩
  have hWopen : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hpull : IsCoherentIdeal W (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) := (hI.pull_idl hXvar hWopen hOver hpiZ).1
  obtain ⟨R0c, hR0c, hdom0⟩ := hOver Rc hRcW
  obtain ⟨B, hBc, hR0B, hBX, l, hl⟩ := hgenX R0c hR0c
  obtain ⟨A1, hA1, hRcA1, hA1W⟩ := hV.pt hWv hRcW
  obtain ⟨S, hSf, hSA1, -, hSgen⟩ := hpull A1 hA1 hA1W
  obtain ⟨g, hg0, hgen⟩ := hprinc Rc hRcW
  have hRcloc : IsLocalSubalgebra Rc := SeminormPointProperties.isLocalSubalgebra_of_center hc
  have hSRc : spanIn Rc S = spanIn Rc {g} := (hSgen Rc hRcA1).symm.trans hgen
  obtain ⟨t, htS, ht0, htgen⟩ := hB.gen_of_princ hRcloc hg0 hSRc
  have hr : ∀ s ∈ S, ∃ r ∈ Rc, s = r * t := by
    intro s hs
    have hs' : s ∈ spanIn Rc {t} := htgen ▸ (Submodule.subset_span hs : s ∈ spanIn Rc S)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs'
    exact ⟨a, a.2, ha.symm⟩
  choose! r hrRc hrs using hr
  obtain ⟨GB, hGB⟩ := hBc.1
  have hBRc : B ≤ Rc := (IdealSheaves.le_of_mem_spec hB hR0B).trans hdom0.1
  have hTfin : (r '' S ∪ (GB : Set K)).Finite := (hSf.image r).union GB.finite_toSet
  have hTRc : r '' S ∪ (GB : Set K) ⊆ Rc := by
    rintro x (⟨s, hs, rfl⟩ | hx)
    · exact hrRc s hs
    · exact hBRc (hGB ▸ Algebra.subset_adjoin hx)
  obtain ⟨f, hfA1, hfu, hTf⟩ := hB.spread hRcA1 hTfin hTRc
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hA₀, hspecA₀⟩ := hB.away_chart hA1 hfA1 hf0
  set A₀ := away A1 f with hA₀def
  have hA₀W : spec A₀ ⊆ W := by
    rw [hspecA₀]; exact fun R hR => hA1W hR.1
  have hRcA₀ : Rc ∈ spec A₀ := by rw [hspecA₀]; exact ⟨hRcA1, hfu⟩
  have hA1Rc : A1 ≤ Rc := IdealSheaves.le_of_mem_spec hB hRcA1
  have hA₀wR : A₀ ≤ w.R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hc.1 (hA1Rc hx)
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hc.1 hfu.2.2
  have hwA₀ : w.R ∈ spec A₀ := hV.chart_mem hWv hA₀W hwRW hA₀wR
  obtain ⟨S₂, hS₂f, hS₂A, hS₂0, hS₂gen⟩ := hβ A₀ hA₀ hA₀W

  set F2 := hS₂f.toFinset with hF2
  let eF := F2.equivFin
  let b : Fin F2.card → K := fun j => ((eF.symm j : F2) : K)
  have hbS : ∀ j, b j ∈ S₂ := fun j => hS₂f.mem_toFinset.mp (eF.symm j).2
  have hrange : Set.range b = S₂ := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact hbS j
    · intro hx
      refine ⟨eF ⟨x, hS₂f.mem_toFinset.mpr hx⟩, ?_⟩
      simp [b]
  have hcomb : ∀ x ∈ spanIn A₀ S₂, ∃ a : Fin F2.card → K, (∀ j, a j ∈ A₀) ∧ x = ∑ j, a j * b j := by
    intro x hx
    have hx' : x ∈ Submodule.span A₀ (Set.range b) := by rw [hrange]; exact hx
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun A₀).mp hx'
    refine ⟨fun j => (c j : K), fun j => (c j).2, ?_⟩
    rw [← hc']
    rfl
  have hRcS₂ : S₂ ⊆ Rc := fun x hx => IdealSheaves.le_of_mem_spec hB hRcA₀ (hS₂A hx)

  obtain ⟨gm, hgm, -, -, hgmax, hinorm⟩ := SeminormPointProperties.exists_mem_idealNorm_eq_toFun hWv hβ hRcW hc
  have hgm1 : w.v gm = Real.exp (-1) := hinorm.symm.trans hnorm
  obtain ⟨g', hg'S, hg'max⟩ := SeminormPointProperties.exists_mem_forall_v_le_of_spanIn hc hS₂f (let ⟨f, hf, _⟩ := hS₂0; ⟨f, hf⟩) hRcS₂
  have hβRc : β Rc = spanIn Rc S₂ := hS₂gen Rc hRcA₀
  have hg'eq : w.v g' = Real.exp (-1) := by
    apply le_antisymm
    · rw [← hgm1]
      exact (hgmax g' (hβRc ▸ Submodule.subset_span hg'S)).2
    · rw [← hgm1]
      exact (hg'max gm (hβRc ▸ hgm)).2

  have hA1A₀ : A1 ≤ A₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htA₀ : t ∈ A₀ := hA1A₀ (hSA1 htS)
  have hspecA1 : ∀ R ∈ spec A₀, R ∈ spec A1 := fun R hR => by
    rw [hspecA₀] at hR; exact hR.1
  have hpullt : ∀ R ∈ spec A₀, pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = spanIn R {t} := by
    intro R hR
    rw [hSgen R (hspecA1 R hR)]
    have hA₀R : A₀ ≤ R := IdealSheaves.le_of_mem_spec hB hR
    show (Submodule.span R S : Set K) = Submodule.span R {t}
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro s hs
      have hrR : r s ∈ R := hA₀R (hTf (Or.inl ⟨s, hs, rfl⟩))
      have e : s = (⟨r s, hrR⟩ : R) • t := hrs s hs
      rw [SetLike.mem_coe, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span htS

  have hrad : ∀ R ∈ spec A₀, ∃ n : ℕ, t ^ n ∈ spanIn R S₂ := by
    intro R hR
    have ht : t ∈ pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R := by
      rw [hpullt R hR]; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hβZ R (hA₀W hR) ht
    refine ⟨n, ?_⟩
    rw [hS₂gen R hR, IdealSheaves.spanIn_spanIn_of_le le_rfl] at hn
    exact hn
  let TT : Set K := {x | x ∈ A₀ ∧ ∃ n : ℕ, x * t ^ n ∈ spanIn A₀ S₂}
  obtain ⟨T', hT'sub, hT'fin, hT'cov⟩ := hB.qc hA₀ (show TT ⊆ A₀ from fun x hx => hx.1)
  have hcov : ∀ R ∈ spec A₀, ∃ x ∈ TT, IsUnitIn R x := by
    intro R hR
    obtain ⟨n, hn⟩ := hrad R hR
    obtain ⟨bR, hbA, hbu, hbmem⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).mp hn
    exact ⟨bR, ⟨hbA, n, hbmem⟩, hbu⟩
  choose! nT hnT using fun x (hx : x ∈ T') => (hT'sub hx).2
  set N : ℕ := ∑ x ∈ hT'fin.toFinset, nT x + 1 with hN
  have hT'N : ∀ x ∈ T', x * t ^ N ∈ spanIn A₀ S₂ := by
    intro x hx
    have hle : nT x ≤ N := by
      rw [hN]
      have := Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (hT'fin.mem_toFinset.mpr hx)
      omega
    have e : x * t ^ N = t ^ (N - nT x) * (x * t ^ nT x) := by
      rw [← mul_assoc, mul_comm (t ^ (N - nT x)) x, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]
    exact IdealSheaves.mul_mem_spanIn (A₀.pow_mem htA₀ _) (hnT x hx)
  have h1 : (1 : K) ∈ spanIn A₀ T' := by
    rw [hB.span_local]
    intro R hR
    obtain ⟨x, hxT', hxu⟩ := hT'cov R hR (hcov R hR)
    have e : (1 : K) = x⁻¹ * x := (inv_mul_cancel₀ hxu.2.1).symm
    rw [e]
    exact IdealSheaves.mul_mem_spanIn hxu.2.2 (Submodule.subset_span hxT')
  have htN : t ^ N ∈ spanIn A₀ S₂ := by
    have key : ∀ y ∈ Submodule.span A₀ T', y * t ^ N ∈ Submodule.span A₀ S₂ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hT'N x hx
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [show (a • x) * t ^ N = a • (x * t ^ N) from smul_mul_assoc a x (t ^ N)]
        exact Submodule.smul_mem _ a hx
    have := key 1 h1
    rwa [one_mul] at this
  obtain ⟨aN, haN, heN⟩ := hcomb _ htN

  have hBA₀ : B ≤ A₀ := by
    rw [← hGB]; exact Algebra.adjoin_le (fun x hx => hTf (Or.inr hx))
  have hlgen : ∀ R ∈ spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l := by
    intro R hR R₀ hR₀ hdom
    have hRloc : IsLocalSubalgebra R := IdealSheaves.isLocalSubalgebra_of_mem_spec hB hR
    obtain ⟨R', ⟨hR'B, hdom'⟩, -⟩ := hB.centre hRloc (hBA₀.trans (IdealSheaves.le_of_mem_spec hB hR))
    have e : R₀ = R' := hV.dom_eq hXvar hR₀ (hBX hR'B) hRloc hdom hdom'
    rw [e]; exact hl R' hR'B
  have hl0 : l ≠ 0 := ne_zero_of_isLocalGeneratorAt hD hBc hR0B (hl R0c hR0B)

  refine ⟨A₀, F2.card, b, t, l, hA₀, hA₀W, ⟨Rc, hRcA₀, hc⟩, hwA₀, fun j => ⟨hS₂A (hbS j), fun R hR => ?_⟩,
    fun f' hf' hf'β => hcomb f' (hB.span_local.mpr fun R hR => (hS₂gen R hR) ▸ hf'β R hR),
    fun j => ?_, ?_, htA₀, ht0, hpullt, ⟨N, by omega, aN, haN, heN⟩, hl0, hlgen⟩
  · rw [hS₂gen R hR]; exact Submodule.subset_span (hbS j)
  · rw [← hgm1]; exact (hgmax (b j) (hβRc ▸ Submodule.subset_span (hbS j))).2
  · rw [← hrange] at hg'S
    obtain ⟨j, hj⟩ := hg'S
    exact ⟨j, hj ▸ hg'eq⟩

end Foliation.Curves.LocalToGlobal
