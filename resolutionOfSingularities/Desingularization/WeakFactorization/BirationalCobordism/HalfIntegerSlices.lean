import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousUnitGenerator
import Desingularization.WeakFactorization.InvariantCharts.QuotientIndependentOfDegree
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedSeminormSpace
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies

universe u
variable (k : Type u) [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

private theorem exists_homogeneous_generators_of_fg (A : Subalgebra k L) (hfg : A.FG)
    (hinv : F.grading.IsInvariant A) :
    ∃ G : Set L, G.Finite ∧ G ⊆ A ∧ (∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) ∧ A ≤ Algebra.adjoin k G := by
  rw [_root_.Desingularization.LogRegularModels.TorusGrading.IsInvariant.eq_1] at hinv
  obtain ⟨S, hS⟩ := hfg
  have hspan : ∀ x ∈ A, ∃ T : Set L, T.Finite ∧ T ⊆ A ∧ (∀ y ∈ T, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) ∧
      x ∈ Submodule.span k T := by
    intro x hx
    have hx' : x ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hinv hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ T : Set L, T.Finite ∧ T ⊆ A ∧
      (∀ y ∈ T, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) ∧ x ∈ Submodule.span k T) hx' ?_ ?_ ?_
    · intro l y hy
      rw [Submodule.mem_inf] at hy
      refine ⟨{y}, Set.finite_singleton y, Set.singleton_subset_iff.mpr hy.2, ?_, Submodule.subset_span rfl⟩
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      refine ⟨l 0, ?_⟩
      rw [GradedExtension.homogeneousPart.eq_1]
      have hl : (fun _ : Fin 1 => l 0) = l := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hl]
      exact hy.1
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, by simp, Submodule.zero_mem _⟩
    · rintro y z ⟨T1, hT1, hT1A, hT1h, hy⟩ ⟨T2, hT2, hT2A, hT2h, hz⟩
      refine ⟨T1 ∪ T2, hT1.union hT2, Set.union_subset hT1A hT2A, ?_, ?_⟩
      · rintro w (hw | hw)
        · exact hT1h w hw
        · exact hT2h w hw
      · exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left hy)
          (Submodule.span_mono Set.subset_union_right hz)
  have hS' : ∀ x ∈ (S : Set L), ∃ T : Set L, T.Finite ∧ T ⊆ A ∧
      (∀ y ∈ T, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) ∧ x ∈ Submodule.span k T := by
    intro x hx
    apply hspan
    rw [← hS]
    exact Algebra.subset_adjoin hx
  choose! T hT using hS'
  refine ⟨⋃ x ∈ (S : Set L), T x, S.finite_toSet.biUnion fun x hx => (hT x hx).1,
    Set.iUnion₂_subset fun x hx => (hT x hx).2.1, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact (hT x hx).2.2.1 y hyx
  · rw [← hS]
    apply Algebra.adjoin_le
    intro x hx
    have h1 : x ∈ Submodule.span k (⋃ x ∈ (S : Set L), T x) :=
      Submodule.span_mono (Set.subset_biUnion_of_mem (u := T) hx) (hT x hx).2.2.2
    have h2 : Submodule.span k (⋃ x ∈ (S : Set L), T x) ≤
        Subalgebra.toSubmodule (Algebra.adjoin k (⋃ x ∈ (S : Set L), T x)) :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact h2 h1

private theorem isLocal_of_mem_spec {A R : Subalgebra k L} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    IsLocalSubalgebra R := by
  rw [_root_.Desingularization.LogRegularModels.spec.eq_1] at hR
  obtain ⟨p, hp, rfl⟩ := hR
  have memA : ∀ x ∈ A, x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := fun x hx => by
    rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
    exact Algebra.subset_adjoin (Or.inl hx)
  have memInv : ∀ b : A, b ∉ p → ((b : L))⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun b hb => by
      rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1]
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have ne0 : ∀ b : A, b ∉ p → (b : L) ≠ 0 := fun b hb h => hb (by
    rw [show b = 0 from Subtype.ext h]
    exact p.zero_mem)
  have one_nmem : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  have key : ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p,
      ∃ a ∈ A, ∃ b : A, b ∉ p ∧ x = a / (b : L) := by
    intro x hx
    rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨x, hx, 1, one_nmem, by simp⟩
      · exact ⟨1, A.one_mem, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k L r, A.algebraMap_mem r, 1, one_nmem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      refine ⟨a * d + c * b, add_mem (mul_mem ha d.2) (mul_mem hc b.2), b * d, fun h => ?_, ?_⟩
      · rcases hp.mem_or_mem h with h | h
        · exact hb h
        · exact hd h
      · have hb0 := ne0 b hb
        have hd0 := ne0 d hd
        rw [Subalgebra.coe_mul]
        field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      refine ⟨a * c, mul_mem ha hc, b * d, fun h => ?_, ?_⟩
      · rcases hp.mem_or_mem h with h | h
        · exact hb h
        · exact hd h
      · rw [Subalgebra.coe_mul]
        field_simp
  rw [IsLocalSubalgebra.eq_1]
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := key x hx
  have hb0 := ne0 b hb
  by_cases hap : (⟨a, ha⟩ : A) ∈ p
  · right
    set c : A := b - ⟨a, ha⟩ with hcdef
    have hc : c ∉ p := fun h => hb (by
      have hbc : b = c + ⟨a, ha⟩ := by simp [hcdef]
      rw [hbc]
      exact p.add_mem h hap)
    have hc0 := ne0 c hc
    have hcL : (c : L) = (b : L) - a := by simp [hcdef]
    have heq : 1 - a / (b : L) = (c : L) * ((b : L))⁻¹ := by
      rw [hcL]
      field_simp
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1, heq]
    refine ⟨mul_mem (memA _ c.2) (memInv b hb), mul_ne_zero hc0 (inv_ne_zero hb0), ?_⟩
    rw [mul_inv, inv_inv]
    exact mul_mem (memInv c hc) (memA _ b.2)
  · left
    have ha0 : a ≠ 0 := fun h => hap (by
      have : (⟨a, ha⟩ : A) = 0 := Subtype.ext h
      rw [this]
      exact p.zero_mem)
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1]
    refine ⟨hx, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem (memA _ b.2) (memInv ⟨a, ha⟩ hap)

private theorem homogeneous_degree_unique {y : L} (hy : y ≠ 0) {δ δ' : ℤ} (h1 : y ∈ F.homogeneousPart δ)
    (h2 : y ∈ F.homogeneousPart δ') : δ = δ' := by
  by_contra hne
  have hl : (fun _ : Fin 1 => δ) ≠ (fun _ => δ') := fun h => hne (congrFun h 0)
  have hd : Disjoint (F.grading.pc fun _ => δ) (F.grading.pc fun _ => δ') := F.grading.5.pairwiseDisjoint hl
  rw [GradedExtension.homogeneousPart.eq_1] at h1 h2
  exact hy ((Submodule.disjoint_def.mp hd) y h1 h2)

theorem one_mem_chartIdeal_of_half_integer_slice [Desingularization.PerfectBaseField k] (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) (hSide : SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D)
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (a : ℕ) (ha1 : 1 ≤ a) (han : a < a₀ + b₀ + 1) (d e : ℕ) (hd : 0 < d)
    (he : e = a * d) (charts : Set (Subalgebra k L)) (hfin : charts.Finite)
    (hsub : charts ⊆ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
    (hcov : quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ) = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, M ∣ N → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + (s : ℚ) / 2), (1 : L) ∈ F.weightIdeal charts (s * N) R := by
  have hGen : ∀ A ∈ charts, ∃ G : Set L, G.Finite ∧ G ⊆ A ∧ (∀ y ∈ G, ∃ δ : ℤ, y ∈ F.homogeneousPart δ) ∧
      A ≤ Algebra.adjoin k G := by
    intro A hA
    obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hsub hA
    obtain ⟨hc, hinv, -⟩ := hD hH V hV hVY d e hd h hprod
    rw [_root_.Desingularization.LogRegularModels.IsAffineChart.eq_1] at hc
    exact exists_homogeneous_generators_of_fg k F _ hc.1 hinv
  choose! G hG using hGen
  set S : Set L := ⋃ A ∈ charts, G A with hSdef
  have hSfin : S.Finite := hfin.biUnion fun A hA => (hG A hA).1
  have hShom : ∀ y ∈ S, ∃ δ : ℤ, y ∈ F.homogeneousPart δ := by
    intro y hy
    simp only [hSdef, Set.mem_iUnion] at hy
    obtain ⟨A, hA, hyA⟩ := hy
    exact (hG A hA).2.2.1 y hyA
  choose! deg hdeg using hShom
  have hΔ : {δ : ℤ | ∃ y ∈ S, y ≠ 0 ∧ y ∈ F.homogeneousPart δ}.Finite := by
    refine (hSfin.image deg).subset ?_
    rintro δ ⟨y, hyS, hy0, hyδ⟩
    exact ⟨y, hyS, homogeneous_degree_unique k F hy0 (hdeg y hyS) hyδ⟩
  obtain ⟨B, hB⟩ := (hΔ.image Int.natAbs).bddAbove
  refine ⟨B.factorial, Nat.factorial_pos B, ?_⟩
  intro N hMN s hs R hR
  have hR' := hR
  simp only [quotientAtWeight, weightSliceSpace, Set.mem_ofPred_eq] at hR'
  obtain ⟨hRB, a1, ha1w, a2, ha2w, h1, h2⟩ := hR'
  have hRa : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ) := by
    simp only [quotientAtWeight, weightSliceSpace, Set.mem_ofPred_eq]
    refine ⟨hRB, a1, ha1w, a2, ha2w, ?_, ?_⟩
    · rcases hs with rfl | rfl
      · push_cast at h1
        have h3 : (a1 : ℚ) < a + 1 := by linarith
        have h4 : a1 < a + 1 := by exact_mod_cast h3
        exact_mod_cast (by omega : a1 ≤ a)
      · push_cast at h1
        linarith
    · rcases hs with rfl | rfl
      · push_cast at h2
        linarith
      · push_cast at h2
        have h3 : (a : ℚ) < a2 + 1 := by linarith
        have h4 : a < a2 + 1 := by exact_mod_cast h3
        exact_mod_cast (by omega : a ≤ a2)
  rw [hcov] at hRa
  simp only [Set.mem_iUnion] at hRa
  obtain ⟨A, hA, hRA⟩ := hRa
  have hloc := isLocal_of_mem_spec k hRA
  have hAR : A ≤ R := by
    have hRA' := hRA
    rw [_root_.Desingularization.LogRegularModels.spec.eq_1] at hRA'
    obtain ⟨p, -, hp⟩ := hRA'
    rw [hp, _root_.Desingularization.LogRegularModels.localizationAt.eq_1]
    exact Set.subset_union_left.trans Algebra.subset_adjoin
  obtain ⟨f, hfA, hfu, m, hsm, hfm⟩ := (hSide hH a ha1 han d e hd he A (hsub hA) R hRA s hs).mp hR
  obtain ⟨-, hGA, hGhom, hAG⟩ := hG A hA
  have hGR : Algebra.adjoin k (G A) ≤ R := (Algebra.adjoin_le hGA).trans hAR
  have hU := Desingularization.WeakFactorization.QuotientsAsBlowups.homogeneous_unit_generator F
  rw [Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousUnitGenerator.eq_1] at hU
  obtain ⟨y, hyG, δ, hyδ, hsδ, hyu⟩ := hU (G A) R s hloc hGhom hGR f m (hAG hfA) hfu hfm hsm
  have hyu' := hyu
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hyu'
  obtain ⟨-, hy0, hyinv⟩ := hyu'
  have hyS : y ∈ S := by
    simp only [hSdef, Set.mem_iUnion]
    exact ⟨A, hA, hyG⟩
  have hδB : δ.natAbs ≤ B := hB ⟨δ, ⟨y, hyS, hy0, hyδ⟩, rfl⟩
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    simp at hsδ
  have hdvd : δ.natAbs ∣ N := (Nat.dvd_factorial (Int.natAbs_pos.mpr hδ0) hδB).trans hMN
  obtain ⟨q, hq⟩ := hdvd
  have key : s * (N : ℤ) = δ * q := by
    rcases hs with rfl | rfl
    · have h5 : 0 < δ := by linarith
      rw [hq, Nat.cast_mul, Int.natCast_natAbs, abs_of_pos h5]
      ring
    · have h5 : δ < 0 := by linarith
      rw [hq, Nat.cast_mul, Int.natCast_natAbs, abs_of_neg h5]
      ring
  have hpow : y ^ q ∈ F.homogeneousPart (δ * q) := by
    rw [GradedExtension.homogeneousPart.eq_1] at hyδ ⊢
    rw [F.6] at hyδ ⊢
    rw [HasMuWeight.eq_1] at hyδ ⊢
    obtain ⟨g, hg⟩ := hyδ
    refine ⟨g ^ q, ?_⟩
    rw [hg, zpow_mul, zpow_natCast, mul_pow, map_pow]
  have hinvR : (y ^ q)⁻¹ ∈ R := by
    rw [← inv_pow]
    exact pow_mem hyinv q
  have hmem : y ^ q ∈ {f | ∃ A ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ f ∈ A ∧
      ∃ n ∈ ({s * (N : ℤ)} : Set ℤ), f ∈ F.homogeneousPart n} :=
    ⟨A, hA, hRA, pow_mem (hGA hyG) q, s * N, Set.mem_singleton _, by rw [key]; exact hpow⟩
  rw [GradedExtension.weightIdeal.eq_1, GradedExtension.degreeIdeal.eq_1,
    _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe]
  have h6 := Submodule.smul_mem (Submodule.span R _) (⟨(y ^ q)⁻¹, hinvR⟩ : R) (Submodule.subset_span hmem)
  rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero q hy0)] at h6
  exact h6

end

end Desingularization.WeakFactorization.BirationalCobordism
