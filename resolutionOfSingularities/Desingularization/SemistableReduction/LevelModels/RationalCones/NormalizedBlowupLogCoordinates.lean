import Desingularization.SemistableReduction.LevelModels.RationalCones.OrthantSemistable
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupPointMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

theorem exists_sub_mem_of_weighted_sum_sub_mem {r M : ℕ} (N : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (b : Fin M → Fin r → ℤ) (w : Fin M → ℕ)
    (hb : ∀ i, b i - a ∈ N) (hw : 0 < ∑ i, w i) (hq : (∑ i, w i) • a - ∑ i, w i • b i ∈ N) : ∃ i, a - b i ∈ N := by
  classical
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ, 0 < w i := by
    by_contra hcon; push_neg at hcon
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi => Nat.le_zero.1 (hcon i hi)
    omega
  refine ⟨i0, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, w i0 = n + 1 := ⟨w i0 - 1, by omega⟩
  have key : a - b i0 = ((∑ i, w i) • a - ∑ i, w i • b i) +
      (n • (b i0 - a) + ∑ i ∈ Finset.univ.erase i0, w i • (b i - a)) := by
    have h1 : ∑ i, w i • (b i - a) = ∑ i, w i • b i - (∑ i, w i) • a := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    have h2 : ∑ i, w i • (b i - a) = w i0 • (b i0 - a) + ∑ i ∈ Finset.univ.erase i0, w i • (b i - a) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    rw [hn, succ_nsmul] at h2
    have h3 : ∑ i ∈ Finset.univ.erase i0, w i • (b i - a) =
        ∑ i, w i • b i - (∑ i, w i) • a - (n • (b i0 - a) + (b i0 - a)) := by
      rw [← h1, h2]; abel
    rw [h3]; abel
  rw [key]
  exact N.add_mem hq (N.add_mem (N.nsmul_mem (hb i0) n) (N.sum_mem fun i _ => N.nsmul_mem (hb i) _))

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_laurentMonomial_of_neg_mem_monomialSubmonoid {r : ℕ} (e : Fin r → Kˣ) (S : Subalgebra k K) {x : Fin r → ℤ} (h1 : x ∈ monomialSubmonoid e S)
    (h2 : -x ∈ monomialSubmonoid e S) : Desingularization.LogRegularModels.IsUnitIn S (laurentMonomial e x) :=
  ⟨h1, Units.ne_zero _, by rw [← laurentMonomial_neg]; exact h2⟩

theorem mul_mem_spanIn_singleton (R : Subalgebra k K) {c x : K} (hc : c ∈ R) : c * x ∈ Desingularization.LogRegularModels.spanIn R {x} :=
  Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, rfl⟩

theorem isSemistableAt_normalizedBlowup_of_logCoordinates (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedExtension k)
    (hUnitMonomialExpMemFaceGroup : UnitMonomialExponentMemUnitFaceGroup k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (ϖ : K)
    {R : Subalgebra k K} (hR : R ∈ W) (hRpt : IsPoint R) (C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {ϖ}))
    (a₁ : Fin C.r → ℤ) (u : K) (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hϖ : ϖ = u * laurentMonomial C.e a₁)
    (I Im : Set (Fin C.r → ℤ)) (hIm : Im ⊆ I) (hJR : J R = Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ I, f = laurentMonomial C.e a})
    (H1 : ∀ a ∈ I, ∃ (M : ℕ) (b : Fin M → (Fin C.r → ℤ)) (w : Fin M → ℕ), (∀ i, b i ∈ Im) ∧ 0 < ∑ i, w i ∧
      (∑ i, w i) • a - ∑ i, w i • b i ∈ C.Q)
    (H2 : ∀ b ∈ Im, ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), (∀ a ∈ C.Q, ∀ i, 0 ≤ f a i) ∧ (∀ a ∈ I, ∀ i, 0 ≤ f (a - b) i) ∧
      f a₁ = (fun _ => 1) ∧
      ∀ x, (∀ i, 0 ≤ f x i) → ∃ n : ℕ, 0 < n ∧ n • x ∈ C.Q ⊔ AddSubmonoid.closure ((fun a => a - b) '' I)) :
    ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup W J, IsPoint S → R ≤ S → IsSemistableAt ϖ S := by
  intro S hS hSpt hRS
  classical
  obtain ⟨hSl, hSN, -⟩ := hB.pt hSpt
  obtain ⟨s0, ⟨a, haI, rfl⟩, -, hSb⟩ := (hN.at_pt hW hJ hR hJR).1 ⟨hS, hRS⟩
  have hDS : normalizedBlowupChart R {f | ∃ a ∈ I, f = laurentMonomial C.e a} (laurentMonomial C.e a) ≤ S := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hSb
  have hQM : C.Q ≤ monomialSubmonoid C.e S := fun x hx => mem_monomialSubmonoid.2 (hRS (laurentMonomial_mem C hx))
  have hIa : ∀ b ∈ I, b - a ∈ monomialSubmonoid C.e S := by
    intro b hb
    apply mem_monomialSubmonoid.2
    have : laurentMonomial C.e (b - a) = laurentMonomial C.e b / laurentMonomial C.e a := by
      rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]
    rw [this]
    exact hDS (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨laurentMonomial C.e b, ⟨b, hb, rfl⟩, rfl⟩)))
  obtain ⟨M, b, w, hbIm, hw, hq⟩ := H1 a haI
  obtain ⟨i0, hi0⟩ := exists_sub_mem_of_weighted_sum_sub_mem (monomialSubmonoid C.e S) a b w (fun i => hIa _ (hIm (hbIm i))) hw (hQM hq)
  obtain ⟨f, hfQ, hfI, hfa, hfsat⟩ := H2 (b i0) (hbIm i0)
  have hIb : ∀ x ∈ I, x - b i0 ∈ monomialSubmonoid C.e S := fun x hx => by
    have : x - b i0 = (x - a) + (a - b i0) := by abel
    rw [this]; exact (monomialSubmonoid C.e S).add_mem (hIa x hx) hi0
  let Q' : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {x | ∀ i, 0 ≤ f x i}
      zero_mem' := by intro i; simp
      add_mem' := by
        intro x y hx hy i
        simp only [map_add, Pi.add_apply]; exact add_nonneg (hx i) (hy i) }
  have hQ' : ∀ x, x ∈ Q' ↔ ∀ i, 0 ≤ f x i := fun x => Iff.rfl
  have hQQ' : C.Q ≤ Q' := fun x hx => hfQ x hx
  have hMg : C.Q ⊔ AddSubmonoid.closure ((fun x => x - b i0) '' I) ≤ monomialSubmonoid C.e S :=
    sup_le hQM (by rw [AddSubmonoid.closure_le]; rintro _ ⟨x, hx, rfl⟩; exact hIb x hx)
  have hQ'S : ∀ x ∈ Q', laurentMonomial C.e x ∈ S := fun x hx => hSN _ (isIntegral_laurentMonomial_of_mem_saturation hMg (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.2 (hfsat x hx)))
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have hmR : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {ϖ}) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf k K := fun R'' => Desingularization.LogRegularModels.spanIn R'' {laurentMonomial C.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {ϖ}) = Desingularization.LogRegularModels.radical R (π₀ R) := hrad1.trans (rad_spanIn R {laurentMonomial C.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates R (π₀ R) := logCoordOfRadEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨g, hgA₀, hgU, hmg⟩ := hB.spread hRA₀ (T := {laurentMonomial C.e a₀, u, u⁻¹}) (by simp)
    (by rintro x (rfl | rfl | rfl); exacts [hmR, hu.1, hu.2.2])
  have hA₁ := hB.away_chart hA₀ hgA₀ hgU.2.1
  have hRA₁ : R ∈ Desingularization.LogRegularModels.spec (away A₀ g) := by rw [hA₁.2]; exact ⟨hRA₀, hgU⟩
  have hGen : IsGeneratedOn (away A₀ g) π₀ {laurentMonomial C.e a₀} :=
    ⟨fun x hx => hmg (by rw [Set.mem_singleton_iff.1 hx]; simp), fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, (a₀' : Fin C.r → ℤ), (hLC : IsEtaleLogChart π₀ (away (away A₀ g) s) C.e C.Q C.y C.W a₀')⟩ :=
    hGC K π₀ (away A₀ g) R hA₁.1 hRA₁ ⟨{laurentMonomial C.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ Desingularization.LogRegularModels.spec (away (away A₀ g) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : away (away A₀ g) s ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hRA
  have hA1A : away A₀ g ≤ away (away A₀ g) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA : Desingularization.LogRegularModels.IsUnitIn (away (away A₀ g) s) u := ⟨hA1A (hmg (by simp)), hu.2.1, hA1A (hmg (by simp))⟩
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun _ => {laurentMonomial C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (away (away A₀ g) s) C.r C.c C.d C.e C.Q Q' C.y C.W a₀' hLC hQQ'
    (addSubmonoid_fg_of_mem_iff_nonneg f Q' hQ') (mem_of_nsmul_mem_of_mem_iff_nonneg f Q' hQ') (fun _ _ => rfl)
  have hA'ch := hLC'.1
  have hint := hLC'.2.2.2.2.2.2.2.1
  have hA'S : Algebra.adjoin k ((away (away A₀ g) s : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial C.e a}) ≤ S :=
    Algebra.adjoin_le (by rintro x (hx | ⟨y, hy, rfl⟩); exacts [hRS (hAR hx), hQ'S y hy])
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl hA'S
  have hA'R' := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hR'A'
  have hAA' : away (away A₀ g) s ≤
      Algebra.adjoin k ((away (away A₀ g) s : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial C.e a}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hRR' : R ≤ R' := le_of_mem_spec_of_dominates hB hRA (hAA'.trans hA'R') hRS hdom
  have hNR' : IsNormal R' := (hB.pt ⟨_, hA'ch, hR'A'⟩).2.1
  have hab : laurentMonomial C.e (a - b i0) ∈ R' := hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hfI a haI, rfl⟩))
  have habU : Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial C.e (a - b i0)) := by
    by_contra hc
    refine (hdom.2 ⟨hab, hc⟩).2 ?_
    exact isUnitIn_laurentMonomial_of_neg_mem_monomialSubmonoid C.e S hi0 (by rw [neg_sub]; exact hIa _ (hIm (hbIm i0)))
  have hD : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / laurentMonomial C.e a) '' {f | ∃ a ∈ I, f = laurentMonomial C.e a}) ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact hRR' hx
    · have : laurentMonomial C.e y / laurentMonomial C.e a = laurentMonomial C.e (y - b i0) * (laurentMonomial C.e (a - b i0))⁻¹ := by
        rw [← laurentMonomial_neg, ← laurentMonomial_add, div_eq_mul_inv, ← laurentMonomial_neg, ← laurentMonomial_add]; congr 1; abel
      show laurentMonomial C.e y / laurentMonomial C.e a ∈ R'
      rw [this]
      exact R'.mul_mem (hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hfI y hy, rfl⟩))) habU.2.2
  have hBR' : normalizedBlowupChart R {f | ∃ a ∈ I, f = laurentMonomial C.e a} (laurentMonomial C.e a) ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hNR' x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hD.trans hR'O)
  have hSR' : S ≤ R' := le_of_mem_spec_of_dominates hB hSb hBR' le_rfl hdom
  have hSeq : R' = S := le_antisymm hdom.1 hSR'
  rw [hSeq] at hR'A'
  refine isSemistableAt_adjoin_laurentMonomial_of_orthant hCS hCG hUnitMonomialExpMemFaceGroup π₀ (away (away A₀ g) s) C.e C.Q Q' C.y C.W a₀' hLC f hQ' hQQ' ϖ u a₁ huA hϖ hfa ?_ S hR'A'
  intro R'' hR''
  have hle := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hR''
  have hmQ : ∀ x ∈ Q', laurentMonomial C.e x ∈ R'' := fun x hx => hle (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have huR : u ∈ R'' ∧ u⁻¹ ∈ R'' := ⟨hle (hAA' huA.1), hle (hAA' huA.2.2)⟩
  have ha₁Q' : a₁ ∈ Q' := fun i => by rw [hfa]; exact zero_le_one
  have ha₀Q' : a₀' ∈ Q' := hLC'.2.2.2.2.2.2.1
  have hϖR : ϖ ∈ R'' := by rw [hϖ]; exact R''.mul_mem huR.1 (hmQ _ ha₁Q')
  rw [rad_spanIn]
  apply rad_eq_of_mem_rad (Set.singleton_subset_iff.2 hϖR) (Set.singleton_subset_iff.2 (hmQ _ ha₀Q'))
  · intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    let n : ℕ := Finset.univ.sup fun i => (f a₀' i).toNat
    have hn : n • a₁ - a₀' ∈ Q' := by
      intro i
      have h1 : (f a₀' i).toNat ≤ n := Finset.le_sup (f := fun i => (f a₀' i).toNat) (Finset.mem_univ i)
      have h2 : f (n • a₁ - a₀') i = (n : ℤ) - f a₀' i := by
        rw [map_sub, map_nsmul, hfa]; simp
      rw [h2]; have := Int.self_le_toNat (f a₀' i); omega
    refine ⟨hϖR, n, ?_⟩
    have : ϖ ^ n = (u ^ n * laurentMonomial C.e (n • a₁ - a₀')) * laurentMonomial C.e a₀' := by
      have h0 : ϖ ^ n = (u * laurentMonomial C.e a₁) ^ n := congrArg (fun z => z ^ n) hϖ
      rw [h0, mul_pow, ← laurentMonomial_nsmul, mul_assoc, ← laurentMonomial_add]; congr 2; abel
    rw [this]
    exact mul_mem_spanIn_singleton R'' (R''.mul_mem (R''.pow_mem huR.1 n) (hmQ _ hn))
  · intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    obtain ⟨n, hn⟩ := hint a₁ ha₁Q'
    refine ⟨hmQ _ ha₀Q', n, ?_⟩
    have : laurentMonomial C.e a₀' ^ n = (laurentMonomial C.e (n • a₀' - a₁) * u⁻¹) * ϖ := by
      have h0 : (laurentMonomial C.e (n • a₀' - a₁) * u⁻¹) * ϖ = (laurentMonomial C.e (n • a₀' - a₁) * u⁻¹) * (u * laurentMonomial C.e a₁) :=
        congrArg (fun z => (laurentMonomial C.e (n • a₀' - a₁) * u⁻¹) * z) hϖ
      have h1 : laurentMonomial C.e (n • a₀') = laurentMonomial C.e (n • a₀' - a₁) * laurentMonomial C.e a₁ := by
        rw [← laurentMonomial_add]; congr 1; abel
      have hu0 : u ≠ 0 := hu.2.1
      rw [h0, ← laurentMonomial_nsmul, h1]; field_simp
    rw [this]
    exact mul_mem_spanIn_singleton R'' (R''.mul_mem (hmQ _ hn) huR.2)
end

end Desingularization.SemistableReduction.LevelSubrings
