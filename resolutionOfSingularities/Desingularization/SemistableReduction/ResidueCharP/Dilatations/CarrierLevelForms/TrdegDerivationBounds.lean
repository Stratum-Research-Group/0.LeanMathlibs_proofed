import Mathlib

open scoped IntermediateField.algebraAdjoinAdjoin
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

theorem trdeg_le_card_of_formallyUnramified_mem_adjoin {kk K' P : Type u} [Field kk] [Field K'] [Algebra kk K'] [CommRing P] [Algebra P K']
    [Algebra.FormallyUnramified P K'] [Algebra.EssFiniteType kk K'] {ι : Type} [Fintype ι] (x : ι → K')
    (hP : ∀ z : P, algebraMap P K' z ∈ IntermediateField.adjoin kk (Set.range x)) :
    Algebra.trdeg kk K' ≤ ((Fintype.card ι : ℕ) : Cardinal.{u}) := by
  classical
  set E := IntermediateField.adjoin kk (Set.range x)
  let _ : Algebra P E := ((algebraMap P K').codRestrict E.toSubfield.toSubring fun z => hP z).toAlgebra
  have : IsScalarTower P E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified E K' := Algebra.FormallyUnramified.of_restrictScalars P E K'
  have : Algebra.EssFiniteType E K' := Algebra.EssFiniteType.of_comp kk E K'
  have hsep : Algebra.IsSeparable E K' := (Algebra.FormallyUnramified.iff_isSeparable E K').1 inferInstance
  have halg : Algebra.IsAlgebraic E K' := inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin kk (Set.range x)) K' :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin kk (Set.range x)) E K'
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk kk (Set.range x)).trans ?_
  have h1 := Cardinal.mk_range_le_lift (f := x)
  rw [Cardinal.mk_fintype] at h1
  simpa using h1

theorem derivation_eq_zero_of_isSeparable {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K'] (s : Set K')
    [Algebra.IsSeparable (IntermediateField.adjoin kk s) K'] (D : Derivation kk K' K') (h : ∀ a ∈ s, D a = 0) : D = 0 := by
  set F := IntermediateField.adjoin kk s
  have hF : ∀ a ∈ F, D a = 0 := by
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap a => exact D.map_algebraMap a
    | add a b _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | inv a _ h1 => rw [Derivation.leibniz_inv, h1, smul_zero]
    | mul a b _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]
  let D' : Derivation F K' K' := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := fun c a => by
        have hc : D (algebraMap F K' c) = 0 := hF _ c.2
        rw [Algebra.smul_def, Derivation.leibniz, RingHom.id_apply, hc, smul_zero, add_zero]
        rfl }
    (fun a b => D.leibniz a b)
  have : Algebra.FormallyUnramified F K' := Algebra.FormallyUnramified.of_isSeparable F K'
  have hsub : Subsingleton (Ω[K'⁄F]) := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  ext a
  have h1 : D'.liftKaehlerDifferential (KaehlerDifferential.D F K' a) = D' a :=
    Derivation.liftKaehlerDifferential_comp_D D' a
  rw [Subsingleton.elim (KaehlerDifferential.D F K' a) 0, map_zero] at h1
  exact h1.symm

theorem card_le_trdeg_of_det_ne_zero {kk K' : Type u} [Field kk] [PerfectField kk] [Field K'] [Algebra kk K'] [Algebra.EssFiniteType kk K']
    {N : Type} [Fintype N] [DecidableEq N] (D : N → Derivation kk K' K') (x : N → K')
    (hdet : (Matrix.of fun j l => D l (x j)).det ≠ 0) : ((Fintype.card N : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg kk K' := by
  classical
  obtain ⟨s, hs, H⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField kk K'
  let ev : Derivation kk K' K' →ₗ[K'] (s → K') :=
    { toFun := fun d i => d i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    exact derivation_eq_zero_of_isSeparable (s : Set K') d fun a ha => congrFun hd ⟨a, ha⟩
  have hli : LinearIndependent K' D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (Matrix.of fun j l => D l (x j)).mulVec c = 0 := by
      ext j
      let evx : Derivation kk K' K' →ₗ[K'] K' :=
        { toFun := fun d => d (x j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have h1 : ∑ l, c l • evx (D l) = 0 := by
        have := congrArg evx hc
        rwa [map_sum, map_zero, Finset.sum_congr rfl fun l _ => map_smul evx (c l) (D l)] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
    exact fun i => congrFun this i
  have hli' : LinearIndependent K' (ev ∘ D) := hli.map' ev (LinearMap.ker_eq_bot.2 hev)
  have hle := hli'.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hle
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast hle

noncomputable def linearCoeffDerivation {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K'] {σ : Type} (τ : K' →ₐ[kk] MvPowerSeries σ K')
    (hm : ∀ f, MvPowerSeries.constantCoeff (τ f) = f) (l : σ) : Derivation kk K' K' :=
  Derivation.mk'
    { toFun := fun f => MvPowerSeries.coeff (Finsupp.single l 1) (τ f)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by rw [map_smul, RingHom.id_apply]; rfl }
    (fun a b => by
      classical
      show MvPowerSeries.coeff (Finsupp.single l 1) (τ (a * b)) = a • MvPowerSeries.coeff (Finsupp.single l 1) (τ b) +
        b • MvPowerSeries.coeff (Finsupp.single l 1) (τ a)
      rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
      simp [Finset.Nat.antidiagonal_succ, hm, mul_comm])

theorem taylorDerivation_apply {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K'] {σ : Type} (τ : K' →ₐ[kk] MvPowerSeries σ K')
    (hm : ∀ f, MvPowerSeries.constantCoeff (τ f) = f) (l : σ) (f : K') :
    linearCoeffDerivation τ hm l f = MvPowerSeries.coeff (Finsupp.single l 1) (τ f) := rfl

theorem essFiniteType_of_fg_of_fraction {kk K' : Type u} [Field kk] [Field K'] [Algebra kk K'] (A : Subalgebra kk K') (hA : A.FG)
    (hF : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : Algebra.EssFiniteType kk K' := by
  have : IsFractionRing A K' := IsFractionRing.of_field (R := A) (K := K') fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have : Algebra.FiniteType kk A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : Algebra.EssFiniteType A K' := Algebra.EssFiniteType.of_isLocalization K' (nonZeroDivisors A)
  exact Algebra.EssFiniteType.comp kk A K'

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
