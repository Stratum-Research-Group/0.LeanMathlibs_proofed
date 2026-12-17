import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.TranscendenceDegreeOfComponent
import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem prod_eq_prod_fiber_mul_prod_compl {Γ ι : Type} [Fintype Γ] [Fintype ι] [DecidableEq Γ] {M : Type u} [CommMonoid M]
    (v : Γ × ι → M) (γ : Γ) {s : ℕ} (e : {x : Γ × ι // x.1 ≠ γ} ≃ Fin s) :
    ∏ x, v x = (∏ b, v (γ, b)) * ∏ b, v (e.symm b) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : Γ × ι => x.1 = γ)]
  congr 1
  · exact Fintype.prod_equiv
      { toFun := fun x => x.1.2, invFun := fun b => ⟨(γ, b), rfl⟩,
        left_inv := fun x => by obtain ⟨⟨g, b⟩, h⟩ := x; simp only at h; subst h; rfl,
        right_inv := fun b => rfl } _ _ (fun x => by obtain ⟨⟨g, b⟩, h⟩ := x; simp only at h; subst h; rfl)
  · exact Fintype.prod_equiv e _ _ (fun x => by simp)

theorem isUnitIn_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (κ : K →ₐ[k] K')
    {R : Subalgebra k K} {S : Subalgebra k K'} (hRS : ∀ f ∈ R, κ f ∈ S) {u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.IsUnitIn S (κ u) :=
  ⟨hRS _ hu.1, by simpa using hu.2.1, by rw [← map_inv₀]; exact hRS _ hu.2.2⟩

theorem isUnitIn_of_hasCenter {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K}
    (hR : w.HasCenter R) (hS : w.HasCenter S) {b : K} (hbR : b ∈ R) (hb : Desingularization.LogRegularModels.IsUnitIn S b) : Desingularization.LogRegularModels.IsUnitIn R b := by
  have h1 := (hS.2 b hb.1)
  have h2 : ¬ w.v b < 1 := fun h => h1.2.1 h hb
  by_contra hn
  exact h2 ((hR.2 b hbR).2.2 hn)

theorem isMonomial_prod (hRS : RegularChartLogCoordCorrespondence k) {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem w) {β : Type}
    (s : Finset β) (f : β → K) (h : ∀ b ∈ s, C.IsMonomial (f b)) : C.IsMonomial (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [Desingularization.LogRegularModels.IsUnitIn, C.R.one_mem]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hRS.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

theorem exists_logCoordinateSystem_coordinateTranslations (hRS : RegularChartLogCoordCorrespondence k) (hGE : GaussExtensionProperties k) (hB : DeformationExtensionProperties k) (hRM : IsMonomialOfRadicalEqBoundary k)
    {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] [DecidableEq ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
    {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) [DecidableEq X.Γ] {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hc : IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hG : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) (hrng : ∀ γ b, 0 < X.r γ b ∧ X.r γ b < 1)
    (γ : X.Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b))
    (R : Subalgebra k A₁.K) (px : A₀.K) (hcen : η₁.HasCenter R) (hκR : ∀ f ∈ (X.C γ).R, κ f ∈ R) (hvR : ∀ a, v a ∈ R)
    (hpxC : ic px ∈ (X.C γ).R) (hμC : ∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R)
    (hrad : Desingularization.LogRegularModels.radical (X.C γ).R {ic px} = Desingularization.LogRegularModels.radical (X.C γ).R {∏ i, (X.C γ).x i}) (hpx0 : px ≠ 0)
    (hT : ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R) :
    ∃ (σ : LogCoordinateSystem η₁) (α : σ.CoordinateIndex → SeriesAlgHom k A₁.K Unit) (em : (X.C γ).CoordinateIndex ↪ σ.CoordinateIndex),
      LiesOverRegular σ R (i₁ px * ∏ a, v a) ∧ (∀ l, σ.IsCoordinateTranslation l (α l)) ∧
      (∀ l, l ∉ Set.range em → (∀ f, α l (i₁ f) = MvPowerSeries.C (i₁ f)) ∧
        ∀ x, MapsToUnitMultiple ((⊥ : Subalgebra k A₁.K) : Set A₁.K) (α l) (v x)) ∧
      (∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => X.m) (α l)) ∧
      (∀ a (αc : SeriesAlgHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc → ExtendsFixing κ (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α (em a))) ∧
      IsLocalizationOf (Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) σ.R ∧
      (∀ i, (∃ j, σ.x i = κ ((X.C γ).x j)) ∨ ∃ x, σ.x i = v x) ∧
      (∀ j, κ (ic px) / κ ((X.C γ).x j) ∈ σ.R) := by
  classical
  set C := X.C γ with hCdef
  let e := Fintype.equivFin {x : X.Γ × ι // x.1 ≠ γ}
  let w' : {x : X.Γ × ι // x.1 ≠ γ} → A₁.K := fun x => v x
  let w : Fin (Fintype.card {x : X.Γ × ι // x.1 ≠ γ}) → A₁.K := fun b => v (e.symm b)
  have hvc : IsPureTranscendentalExtension ic μ := ⟨hc.indep, hc.gen⟩
  let E0 : {x : X.Γ × ι // x.1 ≠ γ} ⊕ ι ≃ X.Γ × ι :=
    { toFun := fun a => Sum.elim (fun x => x.1) (fun b => (γ, b)) a
      invFun := fun x => if h : x.1 = γ then Sum.inr x.2 else Sum.inl ⟨x, h⟩
      left_inv := fun a => by
        rcases a with x | b
        · simp [x.2]
        · simp
      right_inv := fun x => by
        by_cases h : x.1 = γ
        · simp only [h, dite_true, Sum.elim_inr]; ext <;> simp [h]
        · simp [h] }
  have hall : IsPureTranscendentalExtension i₁ (Sum.elim w' (fun b => v (γ, b))) := by
    have := isPureTranscendentalExtension_comp_equiv i₁ v E0 ⟨h1.indep, h1.gen⟩
    convert this using 1
    funext a; rcases a with x | b <;> rfl
  have hw' : IsPureTranscendentalExtension κ w' := isPureTranscendentalExtension_of_factorization ic μ i₁ κ (fun b => v (γ, b)) w' hvc hκ1 hκ2 hall
  have hw : IsPureTranscendentalExtension κ w := isPureTranscendentalExtension_comp_equiv κ w' e.symm hw'
  let e2 : ι ⊕ {x : X.Γ × ι // x.1 ≠ γ} ≃ X.Γ × ι := (Equiv.sumComm _ _).trans E0
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 := fun a => (hrng a.1 a.2).1
  have hgk : IsGaussExtension κ w' (fun a => X.r a.1.1 a.1.2) (X.ζ γ) η₁ :=
    isGaussExtension_of_factorization hGE e2 ic μ i₁ κ v (fun a => X.r a.1 a.2) η (X.ζ γ) η₁ hvc hκ1 hκ2 hw' hpos (X.cell γ).2.1 hG
  have hunit : ∀ a, Desingularization.LogRegularModels.IsUnitIn η₁.R (v a) := (hGE.top ⟨h1.indep, h1.gen⟩ hG hpos).2
  obtain ⟨σ, em, nv, hloc, hem, hnv, hnvinj, hdis, hcov, hxc, hprodx, hmonx⟩ :=
    exists_logCoordinateSystem_of_adjoin hRS C κ w hw hgk.1 (fun b => ⟨hunit _, by rw [hG.2.2.1]; exact (hrng _ _).2⟩)
  obtain ⟨⟨q, hq, -⟩, hax, -⟩ := hRS.ball C
  have hsep : IsSeparablyGenerated k C.coord := hq.2.1
  have hαex : ∀ l, ∃ α' : SeriesAlgHom k A₁.K Unit, σ.IsCoordinateTranslation l α' ∧
      (∀ a, l = em a → ∀ αc : SeriesAlgHom k Ac.K Unit, C.IsCoordinateTranslation a αc → ExtendsFixing κ w' αc α') ∧
      (∀ b, l = nv b → (∀ f, α' (κ f) = MvPowerSeries.C (κ f)) ∧
        ∀ b', α' (w b') = if b' = b then MvPowerSeries.C (w b') * (1 + MvPowerSeries.X ()) else MvPowerSeries.C (w b')) := by
    intro l
    rcases hcov l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨αc₀, hαc₀, -⟩ := hax a
      obtain ⟨α', -, hext, hαx⟩ := exists_isCoordinateTranslation_extendsFixing hGE C σ em nv κ w w' hw' (fun b => ⟨e.symm b, rfl⟩) hem
        (fun b => (hnv b).1) hdis hcov a αc₀ hαc₀
      refine ⟨α', hαx, fun a' ha' αc hαc => ?_, fun b hb => absurd hb (hdis a b)⟩
      obtain rfl := em.injective ha'
      have : αc = αc₀ := hB.uniq C.coord αc αc₀ hsep (fun f => by rw [hαc.1 f, hαc₀.1 f])
        (fun i => by rw [hαc.2 i, hαc₀.2 i])
      rw [this]; exact hext
    · obtain ⟨τ, -, h1τ, h2τ, haxτ⟩ := exists_isCoordinateTranslation_one_add_X hB C σ em nv κ w hw (fun a => (hem a).1) hnv hnvinj hdis hcov b
      refine ⟨τ, haxτ, fun a ha => absurd ha.symm (hdis a b), fun b' hb' => ?_⟩
      obtain rfl := hnvinj hb'
      exact ⟨h1τ, h2τ⟩
  choose α hα using hαex
  have hCx : ∀ i, C.x i ∈ C.R := fun i => ((hRS.mon C).1 i).1
  have hκσ : ∀ f ∈ C.R, κ f ∈ σ.R := fun f hf => hloc.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hwσ : ∀ b, w b ∈ σ.R := fun b => hloc.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hvγ : ∀ b, v (γ, b) = κ (μ b) := fun b => (hκ2 b).symm
  have hvσ : ∀ x, v x ∈ σ.R := by
    intro x
    by_cases h : x.1 = γ
    · obtain ⟨g, b⟩ := x; simp only at h; subst h
      rw [hvγ]; exact hκσ _ (hμC b).1
    · have : v x = w (e ⟨x, h⟩) := by simp [w]
      rw [this]; exact hwσ _
  have hEσ : Algebra.adjoin k (κ '' (C.R : Set Ac.K) ∪ Set.range v) ≤ σ.R :=
    Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨x, rfl⟩); exacts [hκσ f hf, hvσ x])
  have hσR : σ.R ≤ R := by
    intro z hz
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc.2 z hz
    have hAR : Algebra.adjoin k (κ '' (C.R : Set Ac.K) ∪ Set.range w) ≤ R :=
      Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩); exacts [hκR f hf, hvR _])
    have hbR := isUnitIn_of_hasCenter hcen σ.cen (hAR hb) hu
    rw [div_eq_mul_inv]; exact R.mul_mem (hAR ha) hbR.2.2
  have hpx0' : ic px ≠ 0 := by simpa using hpx0
  obtain ⟨hMonpx, hdivx, -⟩ := hRM C (ic px) (ic px) hpxC hpx0' hrad hpxC hpx0' (by rw [div_self hpx0']; exact C.R.one_mem)
  have hMonμ : ∀ b, C.IsMonomial (μ b) := fun b =>
    (hRM C (ic px) (μ b) hpxC hpx0' hrad (hμC b).1 (hc.indep.ne_zero b) (hμC b).2).2.2
  have hw0 : ∏ b, w b ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => (hunit _).2.1
  have hpeq : i₁ px * ∏ a, v a = κ (ic px * ∏ b, μ b) * ∏ b, w b := by
    rw [prod_eq_prod_fiber_mul_prod_compl v γ e, map_mul, map_prod, hκ1]
    simp only [hvγ, w]; ring
  have hdivj : ∀ j, ic px / C.x j ∈ C.R := by
    intro j
    have h := Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ j)
    have hP : ∏ i ∈ Finset.univ.erase j, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    have : ic px / C.x j = (ic px / ∏ i, C.x i) * ∏ i ∈ Finset.univ.erase j, C.x i := by
      rw [← h]; field_simp [C.x_ne j, hP]
    rw [this]; exact C.R.mul_mem hdivx (Subalgebra.prod_mem _ fun i _ => hCx i)
  have hμprod : ∏ b, μ b ∈ C.R := Subalgebra.prod_mem _ fun b _ => (hμC b).1
  have hpσ : i₁ px * ∏ a, v a ∈ σ.R :=
    σ.R.mul_mem (by rw [← hκ1]; exact hκσ _ hpxC) (Subalgebra.prod_mem _ fun x _ => hvσ x)
  have hMonp : σ.IsMonomial (i₁ px * ∏ a, v a) := by
    obtain ⟨a, hua⟩ := ((hRS.mon C).2.2.2.1 _ _ hMonpx (isMonomial_prod hRS C _ _ fun b _ => hMonμ b)).1
    obtain ⟨a', ha'⟩ := hmonx a (fun _ => 1)
    refine ⟨a', ?_⟩
    have : (i₁ px * ∏ a, v a) / ∏ i, σ.x i ^ a' i = κ ((ic px * ∏ b, μ b) / ∏ j, C.x j ^ a j) := by
      rw [ha', hpeq, map_div₀]; simp only [zpow_one]; exact mul_div_mul_right _ _ hw0
    rw [this]; exact isUnitIn_map κ hκσ hua
  have hdivp : (i₁ px * ∏ a, v a) / ∏ i, σ.x i ∈ σ.R := by
    rw [hpeq, hprodx, mul_div_mul_right _ _ hw0, map_mul, mul_div_right_comm, ← map_div₀]
    exact σ.R.mul_mem (hκσ _ hdivx) (hκσ _ hμprod)
  obtain ⟨T, j, N, hTf, hjE, hj0, hN, hTj, hTloc⟩ := hT
  refine ⟨σ, α, em, ⟨hσR, hpσ, hMonp, hdivp, T, j, N, hTf, hEσ hjE, hj0, hN, fun g hg => ?_, ?_⟩,
    fun l => (hα l).1, ?_, ?_, fun a αc hαc => (hα (em a)).2.1 a rfl αc hαc, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hTj g hg; exact ⟨n, hEσ hn⟩
  · refine isLocalizationOf_mono hTloc (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
    · rintro z ((hz | hz) | hz)
      · exact Or.inl (hEσ (Algebra.subset_adjoin (Or.inl hz)))
      · exact Or.inl (hEσ (Algebra.subset_adjoin (Or.inr hz)))
      · exact Or.inr hz
    · rintro z (hz | hz)
      · exact hσR hz
      · exact hTloc.1 (Algebra.subset_adjoin (Or.inr hz))
  · intro l hl
    rcases hcov l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd ⟨a, rfl⟩ hl
    obtain ⟨hf, hwb⟩ := (hα (nv b)).2.2 b rfl
    refine ⟨fun f => by rw [← hκ1]; exact hf _, fun x => ?_⟩
    by_cases h : x.1 = γ
    · obtain ⟨g, b'⟩ := x; simp only at h; subst h
      rw [hvγ]; exact mapsToUnitMultiple_of_eq_C (hf _)
    · have : v x = w (e ⟨x, h⟩) := by simp [w]
      rw [this]
      have h2 := hwb (e ⟨x, h⟩)
      split_ifs at h2
      · exact mapsToUnitMultiple_of_eq_C_mul_one_add_X _ h2
      · exact mapsToUnitMultiple_of_eq_C h2
  · obtain ⟨l, hl⟩ := (X.cell γ).2.2.2.2.2.2
    obtain ⟨αc₀, hαc₀, -⟩ := hax l
    have hext := (hα (em l)).2.1 l rfl αc₀ hαc₀
    have hfix := hGE.invariantRadius_iff αc₀ (α (em l)) (ρ := fun _ => X.m) hw' hgk (fun a => (hpos _).le)
      (fun _ => X.m_pos.le) hαc₀.1 hext
    exact ⟨em l, fun h => hl αc₀ hαc₀ (hfix.1 h)⟩
  · refine isLocalizationOf_mono hloc (Algebra.adjoin_mono ?_) hEσ
    rintro z (hz | ⟨b, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, rfl⟩
  · intro i
    rcases hxc i with ⟨j, hj⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨_, hb⟩
  · intro j
    rw [← map_div₀]; exact hκσ _ (hdivj j)
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
