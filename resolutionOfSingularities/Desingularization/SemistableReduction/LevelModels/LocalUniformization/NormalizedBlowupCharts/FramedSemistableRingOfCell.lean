import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.DegreeZeroTranscendence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem prod_eq_prod_fiber_mul_prod_ne {Γ ι : Type} [Fintype Γ] [Fintype ι] [DecidableEq Γ] {M : Type u} [CommMonoid M]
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
    {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (hRS : ∀ f ∈ R, κ f ∈ S) {u : K} (hu : IsUnitIn R u) : IsUnitIn S (κ u) :=
  ⟨hRS _ hu.1, by simpa using hu.2.1, by rw [← map_inv₀]; exact hRS _ hu.2.2⟩

theorem isUnitIn_of_hasCenter {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {R S : Subalgebra vk.integer K}
    (hR : w.HasCenter R) (hS : w.HasCenter S) {b : K} (hbR : b ∈ R) (hb : IsUnitIn S b) : IsUnitIn R b := by
  have h1 := (hS.2 b hb.1)
  have h2 : ¬ w.v b < 1 := fun h => h1.2.1 h hb
  by_contra hn
  exact h2 ((hR.2 b hbR).2.2 hn)

theorem isMonomial_prod (hRS : SemistableChartLogCoordinates vk) {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} (C : FramedSemistableRing w) {β : Type}
    (s : Finset β) (f : β → K) (h : ∀ b ∈ s, C.IsMonomial (f b)) : C.IsMonomial (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, one_ne_zero, by simp [IsUnitIn, C.R.one_mem]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hRS.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

theorem exists_framedSemistableRing_extending_cellRing (hRS : SemistableChartLogCoordinates vk) (hGE : GaussExtensionProperties vk) (hB : PowerSeriesExtensionProperties vk) (hRM : MonomialOfRadicalEqBoundary vk)
    {A₀ Ac A₁ : LocalizedFrame vk} {ι : Type} [Fintype ι] [DecidableEq ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
    {Ξ : IdealSheaf vk Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) [DecidableEq X.Γ] {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hc : IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hG : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) (hrng : ∀ γ b, 0 < X.r γ b ∧ X.r γ b < 1)
    (γ : X.Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b))
    (R : Subalgebra vk.integer A₁.K) (px : A₀.K) (hcen : η₁.HasCenter R) (hκR : ∀ f ∈ (X.C γ).R, κ f ∈ R) (hvR : ∀ a, v a ∈ R)
    (hpxC : ic px ∈ (X.C γ).R) (hμC : ∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R)
    (hrad : radical (X.C γ).R {ic px} = radical (X.C γ).R {algebraMap k Ac.K (X.C γ).ϖ * ∏ j, (X.C γ).x' j}) (hpx0 : px ≠ 0)
    (hT : ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R) :
    ∃ (σ : FramedSemistableRing η₁) (α : σ.CoordIndex → PowerSeriesHom vk A₁.K Unit) (em : (X.C γ).CoordIndex ↪ σ.CoordIndex),
      LiesOverRegularRing σ R (i₁ px * ∏ a, v a) ∧ (∀ l, σ.IsCoordinateTranslation l (α l)) ∧
      (∀ l, l ∉ Set.range em → (∀ f, α l (i₁ f) = MvPowerSeries.C (i₁ f)) ∧
        ∀ x, ScalesByUnit ((⊥ : Subalgebra vk.integer A₁.K) : Set A₁.K) (α l) (v x)) ∧
      (∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => X.m) (α l)) ∧
      (∀ a (αc : PowerSeriesHom vk Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc → IsExtensionFixing κ (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α (em a))) ∧
      IsLocalizationOf (Algebra.adjoin vk.integer (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) σ.R ∧
      ((∀ i, ∃ j, σ.x i = κ ((X.C γ).x j)) ∧ ∀ i, ∃ x, σ.x' i = v x) ∧
      (∀ j, ∃ n : ℕ, κ (ic px) ^ n / κ ((X.C γ).x j) ∈ σ.R) := by
  classical
  set C := X.C γ with hCdef
  let e := Fintype.equivFin {x : X.Γ × ι // x.1 ≠ γ}
  let w' : {x : X.Γ × ι // x.1 ≠ γ} → A₁.K := fun x => v x
  let w : Fin (Fintype.card {x : X.Γ × ι // x.1 ≠ γ}) → A₁.K := fun b => v (e.symm b)
  have hvc : IsPurelyTranscendentalBy ic μ := ⟨hc.indep, hc.gen⟩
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
  have hall : IsPurelyTranscendentalBy i₁ (Sum.elim w' (fun b => v (γ, b))) := by
    have := isPurelyTranscendentalBy_comp_equiv i₁ v E0 ⟨h1.indep, h1.gen⟩
    convert this using 1
    funext a; rcases a with x | b <;> rfl
  have hw' : IsPurelyTranscendentalBy κ w' := isPurelyTranscendentalBy_of_factor ic μ i₁ κ (fun b => v (γ, b)) w' hvc hκ1 hκ2 hall
  have hw : IsPurelyTranscendentalBy κ w := isPurelyTranscendentalBy_comp_equiv κ w' e.symm hw'
  let e2 : ι ⊕ {x : X.Γ × ι // x.1 ≠ γ} ≃ X.Γ × ι := (Equiv.sumComm _ _).trans E0
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 := fun a => (hrng a.1 a.2).1
  have hgk : IsGaussExtension κ w' (fun a => X.r a.1.1 a.1.2) (X.ζ γ) η₁ :=
    isGaussExtension_of_factor hGE e2 ic μ i₁ κ v (fun a => X.r a.1 a.2) η (X.ζ γ) η₁ hvc hκ1 hκ2 hw' hpos (X.cell γ).2.1 hG
  have hunit : ∀ a, IsUnitIn η₁.R (v a) := (hGE.top ⟨h1.indep, h1.gen⟩ hG hpos).2
  obtain ⟨σ, em, nv, hloc, hem, hnv, hnvinj, hdis, hcov, hxc, hprodx, hmonx⟩ :=
    exists_framedSemistableRing_adjoin_units hRS C κ w hw hgk.1 (fun b => ⟨hunit _, by rw [hG.2.2.1]; exact (hrng _ _).2⟩)
  obtain ⟨⟨q, hq, -⟩, hax, -⟩ := hRS.ball C
  have hsep : IsSeparablyGenerated vk C.coord := hq.2.1
  have hαex : ∀ l, ∃ α' : PowerSeriesHom vk A₁.K Unit, σ.IsCoordinateTranslation l α' ∧
      (∀ a, l = em a → ∀ αc : PowerSeriesHom vk Ac.K Unit, C.IsCoordinateTranslation a αc → IsExtensionFixing κ w' αc α') ∧
      (∀ b, l = nv b → (∀ f, α' (κ f) = MvPowerSeries.C (κ f)) ∧
        ∀ b', α' (w b') = if b' = b then MvPowerSeries.C (w b') * (1 + MvPowerSeries.X ()) else MvPowerSeries.C (w b')) := by
    intro l
    rcases hcov l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨αc₀, hαc₀, -⟩ := hax a
      obtain ⟨α', -, hext, hαx⟩ := exists_isCoordinateTranslation_extension hGE C σ em nv κ w w' hw' (fun b => ⟨e.symm b, rfl⟩) hem
        (fun b => (hnv b).1) hdis hcov a αc₀ hαc₀
      refine ⟨α', hαx, fun a' ha' αc hαc => ?_, fun b hb => absurd hb (hdis a b)⟩
      obtain rfl := em.injective ha'
      have : αc = αc₀ := hB.uniq C.coord αc αc₀ hsep (fun f => by rw [hαc.1 f, hαc₀.1 f])
        (fun i => by rw [hαc.2.2 i, hαc₀.2.2 i])
      rw [this]; exact hext
    · obtain ⟨τ, -, h1τ, h2τ, haxτ⟩ := exists_isCoordinateTranslation_adjoined_coord hB C σ em nv κ w hw (fun a => (hem a).1) hnv hnvinj hdis hcov b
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
  have hEσ : Algebra.adjoin vk.integer (κ '' (C.R : Set Ac.K) ∪ Set.range v) ≤ σ.R :=
    Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨x, rfl⟩); exacts [hκσ f hf, hvσ x])
  have hσR : σ.R ≤ R := by
    intro z hz
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc.2 z hz
    have hAR : Algebra.adjoin vk.integer (κ '' (C.R : Set Ac.K) ∪ Set.range w) ≤ R :=
      Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩); exacts [hκR f hf, hvR _])
    have hbR := isUnitIn_of_hasCenter hcen σ.cen (hAR hb) hu
    rw [div_eq_mul_inv]; exact R.mul_mem (hAR ha) hbR.2.2
  have hpx0' : ic px ≠ 0 := by simpa using hpx0
  obtain ⟨hMonpx, ⟨n, hdivx⟩, -⟩ := hRM C (ic px) (ic px) hpxC hpx0' hrad hpxC hpx0' (by rw [div_self hpx0']; exact C.R.one_mem)
  have hMonμ : ∀ b, C.IsMonomial (μ b) := fun b =>
    (hRM C (ic px) (μ b) hpxC hpx0' hrad (hμC b).1 (hc.indep.ne_zero b) (hμC b).2).2.2
  have hs0 : C.s = 0 := (X.cell γ).2.2.2.1.1
  have hCx' : ∀ j, C.x' j ∈ C.R := fun j => absurd j.2 (by omega)
  have hw0 : ∏ b, w b ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => (hunit _).2.1
  have hPx' : ∏ j, C.x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (C.x'unit j).2.1
  have hDc : (∏ i, C.x i) * ∏ j, C.x' j ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i) hPx'
  have hx0 : κ ((∏ i, C.x i) * ∏ j, C.x' j) ≠ 0 := (map_ne_zero κ).2 hDc
  have hpeq : i₁ px * ∏ a, v a = κ (ic px * ∏ b, μ b) * ∏ b, w b := by
    rw [prod_eq_prod_fiber_mul_prod_ne v γ e, map_mul, map_prod, hκ1]
    simp only [hvγ, w]; ring
  have hdivj : ∀ j, ∃ n : ℕ, ic px ^ n / C.x j ∈ C.R := by
    intro j
    refine ⟨n, ?_⟩
    have h := Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ j)
    have hP : ∏ i ∈ Finset.univ.erase j, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    have : ic px ^ n / C.x j = (ic px ^ n / ((∏ i, C.x i) * ∏ j, C.x' j)) *
        ((∏ i ∈ Finset.univ.erase j, C.x i) * ∏ j, C.x' j) := by
      rw [← h, div_mul_eq_mul_div, div_eq_div_iff (C.x_ne j) (mul_ne_zero (mul_ne_zero (C.x_ne j) hP) hPx')]; ring
    rw [this]
    exact C.R.mul_mem hdivx (C.R.mul_mem (Subalgebra.prod_mem _ fun i _ => hCx i) (Subalgebra.prod_mem _ fun i _ => hCx' i))
  have hμprod : ∏ b, μ b ∈ C.R := Subalgebra.prod_mem _ fun b _ => (hμC b).1
  have hpσ : i₁ px * ∏ a, v a ∈ σ.R :=
    σ.R.mul_mem (by rw [← hκ1]; exact hκσ _ hpxC) (Subalgebra.prod_mem _ fun x _ => hvσ x)
  have hMonp : σ.IsMonomial (i₁ px * ∏ a, v a) := by
    obtain ⟨c, a, b, hc0, hua⟩ := ((hRS.mon C).2.2.2.1 _ _ hMonpx (isMonomial_prod hRS C _ _ fun b _ => hMonμ b)).1
    obtain ⟨a', b', ha'⟩ := hmonx a b (fun _ => 1)
    refine ⟨c, a', b', hc0, ?_⟩
    have : (i₁ px * ∏ a, v a) / (algebraMap k A₁.K c * (∏ i, σ.x i ^ a' i) * ∏ j, σ.x' j ^ b' j) =
        κ ((ic px * ∏ b, μ b) / (algebraMap k Ac.K c * (∏ j, C.x j ^ a j) * ∏ j, C.x' j ^ b j)) := by
      rw [mul_assoc, mul_assoc, ha', hpeq, map_div₀, map_mul κ (algebraMap k Ac.K c), AlgHom.commutes]
      simp only [zpow_one]
      rw [← mul_assoc]; exact mul_div_mul_right _ _ hw0
    rw [this]; exact isUnitIn_map κ hκσ hua
  have hdivp : ∃ n : ℕ, (i₁ px * ∏ a, v a) ^ n / ((∏ i, σ.x i) * ∏ j, σ.x' j) ∈ σ.R := by
    obtain ⟨q, hqR, hq⟩ : ∃ q ∈ C.R, q * ((∏ i, C.x i) * ∏ j, C.x' j) = ic px ^ n := ⟨_, hdivx, div_mul_cancel₀ _ hDc⟩
    refine ⟨n + 1, ?_⟩
    have e0 : (ic px * ∏ b, μ b) ^ (n + 1) =
        q * (ic px * (∏ b, μ b) ^ (n + 1)) * ((∏ i, C.x i) * ∏ j, C.x' j) := by
      rw [mul_pow, pow_succ (ic px) n, ← hq]; ring
    have e1 : (i₁ px * ∏ a, v a) ^ (n + 1) = (κ (q * (ic px * (∏ b, μ b) ^ (n + 1))) * (∏ b, w b) ^ n) *
        (κ ((∏ i, C.x i) * ∏ j, C.x' j) * ∏ b, w b) := by
      rw [hpeq, mul_pow, ← map_pow, e0, map_mul κ (q * (ic px * (∏ b, μ b) ^ (n + 1))), pow_succ (∏ b, w b) n]; ring
    rw [e1, hprodx, mul_div_assoc, div_self (mul_ne_zero hx0 hw0), mul_one]
    exact σ.R.mul_mem (hκσ _ (C.R.mul_mem hqR (C.R.mul_mem hpxC (C.R.pow_mem hμprod _))))
      (σ.R.pow_mem (Subalgebra.prod_mem _ fun b _ => hwσ b) _)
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
      rw [hvγ]; exact scalesByUnit_of_eq_C (hf _)
    · have : v x = w (e ⟨x, h⟩) := by simp [w]
      rw [this]
      have h2 := hwb (e ⟨x, h⟩)
      split_ifs at h2
      · exact scalesByUnit_of_eq_C_mul_one_add_X _ h2
      · exact scalesByUnit_of_eq_C h2
  · obtain ⟨l, hl⟩ := (X.cell γ).2.2.2.2.2.2
    obtain ⟨αc₀, hαc₀, -⟩ := hax l
    have hext := (hα (em l)).2.1 l rfl αc₀ hαc₀
    have hfix := hGE.invariantWithRadius_iff αc₀ (α (em l)) (ρ := fun _ => X.m) hw' hgk (fun a => (hpos _).le)
      (fun _ => X.m_pos.le) hαc₀.1 hext
    exact ⟨em l, fun h => hl αc₀ hαc₀ (hfix.1 h)⟩
  · refine isLocalizationOf_mono hloc (Algebra.adjoin_mono ?_) hEσ
    rintro z (hz | ⟨b, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, rfl⟩
  · refine ⟨hxc.1, fun i => ?_⟩
    rcases hxc.2 i with ⟨j, -⟩ | ⟨b, hb⟩
    · exact absurd j.2 (by omega)
    · exact ⟨_, hb⟩
  · intro j
    obtain ⟨m, hm⟩ := hdivj j
    exact ⟨m, by rw [← map_pow, ← map_div₀]; exact hκσ _ hm⟩
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
