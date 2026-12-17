import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeLogSubmersiveLifts
universe u

theorem cubeLogSmoothLifts (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hSubm : LogSubmersiveOfIsUnitLogJacobian k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k)
    (hMonoidMonomialsAreMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k) (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) : CubeLogSubmersiveLifts k := by
  classical
  intro K K' _ _ _ _ i ι _ v N j j' Gr Gr' σ R R' π π' g tor q tor' q' hQ hpc hT hT' hInd hR hgR hg0 hπ
    hR'sp hdom hπ' hgood hKt hKq hrad hLS
  obtain ⟨c, a, hdet⟩ := hLS
  obtain ⟨h, -⟩ := hT.2.2
  obtain ⟨h', -⟩ := hT'.2.2
  obtain ⟨hq, -⟩ := hInd.1
  obtain ⟨τ', hτ', hmv'⟩ := hA.word_hom [tor', q']
  have hle : R.map i ≤ R' := hdom.1
  have hgR' : i g ∈ R' := hle ⟨g, hgR, rfl⟩
  have hsub' : π' R' ⊆ R' := by
    rw [hπ']; exact spanIn_subset_of_subset R' (by simpa using hgR')
  have hsub : π R ⊆ R := by
    rw [hπ]; exact spanIn_subset_of_subset R (by simpa using hgR)
  have hig0 : i g ≠ 0 := fun h0 => hg0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  have hnz : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact Submodule.subset_span rfl, hig0⟩
  have hCR' : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR'sp).2.1
  have hvR : ∀ b, v b ∈ R' := fun b =>
    hCR' (le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))))
  have hwR : ∀ b, i g ^ N b / v b ∈ R' := fun b =>
    hCR' (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hQ.2.1.ne_zero b
  have hvM : ∀ b, v b ∈ Desingularization.LogRegularModels.monomials π' R' := fun b =>
    mem_mono_of_pow_mem_spanIn_singleton hπ' hgR' (hvR b) (hv0 b) (N b)
      (mem_spanIn_singleton_iff.mpr ⟨_, hwR b, (div_mul_cancel₀ _ (hv0 b)).symm⟩)
  have h1M : (1 : K') ∈ Desingularization.LogRegularModels.monomials π' R' :=
    mem_mono_of_pow_mem_spanIn_singleton hπ' hgR' R'.one_mem one_ne_zero 1 (mem_spanIn_singleton_iff.mpr ⟨i g, hgR', by ring⟩)
  have heM : ∀ l, ∃ m ∈ Desingularization.LogRegularModels.monomials π' R', ∃ m' ∈ Desingularization.LogRegularModels.monomials π' R', i (c.e l : K) = m / m' := by
    intro l
    obtain ⟨b, hb, b', hb', hbb⟩ := exists_sub_eq_of_mem_closure c.Q (Pi.single l 1) (by rw [c.gen]; trivial)
    have hm := (hMonoidMonomialsAreMonomial K π R hR hsub c b hb).1
    have hm' := (hMonoidMonomialsAreMonomial K π R hR hsub c b' hb').1
    refine ⟨_, map_mem_mono_of_map_le i hπ hπ' hle hgR hm, _, map_mem_mono_of_map_le i hπ hπ' hle hgR hm', ?_⟩
    rw [← map_div₀, ← laurentMonomial_sub, ← hbb, laurentMonomial_single]
  have hyR : ∀ l, c.y l ∈ R := by
    intro l
    have : c.y l ∈ Desingularization.LogRegularModels.nonUnits R := by rw [c.maxl]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    exact this.1
  have hWR : ∀ l, c.W l ∈ R := by
    intro l
    have := (c.res.1 (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)).1
    simpa using this
  have hIsPt : IsPoint R' := isPoint_of_mem_spec_cubeChartOfGenerator hB hNF i v N hQ g hR hR'sp hdom
  have htr : Algebra.trdeg k K' = (Fintype.card ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι) : Cardinal.{u}) := by
    rw [trdeg_eq_trdeg_add_card i v hQ.2.1 hQ.2.2, c.dim]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  have hkeep : PreservesCoeffs τ' R' := by
    have := hA.word_keeps [tor', q'] (S := (R' : Set K')) R'.zero_mem (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [hKt, hKq])
    intro f hf; rw [hτ']; exact this f hf
  have hradτ : ∀ f ∈ π' R', HasCoeffsIn (Desingularization.LogRegularModels.radical R' (π' R')) (τ' f) := by
    have hkr := hK.krad tor'.τ hKt hsub' (fun f hf => (hrad f hf).1)
    have h0r : (0 : K') ∈ Desingularization.LogRegularModels.radical R' (π' R') :=
      ⟨R'.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R' _).zero_mem⟩
    intro f hf
    rw [hτ']
    have hw := hasCoeffsIn_composeList_singleton q' _ h0r f (hrad f hf).2
    have key : ∀ d' : Fin tor'.N ⊕ (composeList [q']).σ →₀ ℕ,
        coeff d' (compExpand tor'.τ (composeList [q']).τ f) ∈ Desingularization.LogRegularModels.radical R' (π' R') := by
      intro d'
      rw [coeff_compExpand]
      exact hkr _ (hw _) _
    exact key
  let x : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → K' :=
    Sum.elim (Sum.elim (fun l => i (c.e l : K)) (Sum.elim (fun l => i (c.y l)) (fun l => i (c.W l)))) v
  let ε : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)
  let a' : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ ι → (composeList [tor', q']).σ :=
    Sum.elim (fun l => wordVarMap σ h h' hq (a l)) (fun b => cubeTorusVar (M' := q'.N) σ h' b)
  have hx : ∀ r, if ε r then ∃ m ∈ Desingularization.LogRegularModels.monomials π' R', ∃ m' ∈ Desingularization.LogRegularModels.monomials π' R', x r = m / m' else x r ∈ R' := by
    rintro ((l | l | l) | b)
    · simpa [ε, x] using heM l
    · simpa [ε, x] using hle ⟨_, hyR l, rfl⟩
    · simpa [ε, x] using hle ⟨_, hWR l, rfl⟩
    · simp only [ε, x, Sum.elim_inr, if_true]
      exact ⟨v b, hvM b, 1, h1M, by rw [div_one]⟩
  have ha'1 : ∀ l, a' (Sum.inl l) = wordVarMap σ h h' hq (a l) := fun _ => rfl
  have ha'2 : ∀ b, a' (Sum.inr b) = cubeTorusVar (M' := q'.N) σ h' b := fun _ => rfl
  have WL := coeff_composeList_torus_expand_map i v Gr Gr' σ hpc hT hT' hInd h h' hq
  have W1 : ∀ (u : (composeList [tor, q]).σ) (f : K),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (composeList [tor', q']).σ) 1) ((composeList [tor', q']).τ (i f)) =
        i (coeff (Finsupp.single u 1) ((composeList [tor, q]).τ f)) := WL.1
  have W2 : ∀ (b : ι) (f : K),
      coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b : (composeList [tor', q']).σ) 1) ((composeList [tor', q']).τ (i f)) = 0 :=
    WL.2.1
  have W3 : ∀ (b : ι) (u : (composeList [tor, q]).σ),
      coeff (Finsupp.single (wordVarMap σ h h' hq u : (composeList [tor', q']).σ) 1) ((composeList [tor', q']).τ (v b)) = 0 :=
    WL.2.2.1
  have W4 : ∀ (b b' : ι),
      coeff (Finsupp.single (cubeTorusVar (M' := q'.N) σ h' b' : (composeList [tor', q']).σ) 1) ((composeList [tor', q']).τ (v b)) =
        if b = b' then v b else 0 := WL.2.2.2
  set M := (Matrix.of fun r l => coeff (Finsupp.single (a l) 1)
    (Sum.elim (fun r => C ((c.e r : K)⁻¹) * (composeList [tor, q]).τ (c.e r))
      (Sum.elim (fun r => (composeList [tor, q]).τ (c.y r)) (fun r => (composeList [tor, q]).τ (c.W r))) r)) with hM
  have hmat : (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))) = Matrix.fromBlocks (M.map i) 0 0 1 := by
    ext r l
    rcases r with (r | r | r) | b <;> rcases l with l | b'
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W1 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W2 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;> exact W3 _ _
    · simp [x, ε, ha'1, ha'2, M, hτ', W1, W2, W3, W4, MvPowerSeries.coeff_C_mul, Matrix.one_apply, map_inv₀, hv0] <;>
      exact (congrArg (fun z => (v b)⁻¹ * z) (W4 b b')).trans (by split_ifs <;> simp [hv0 b])
  have hdetU : Desingularization.LogRegularModels.IsUnitIn R' (Matrix.of fun r l => coeff (Finsupp.single (a' l) 1)
      (if ε r then C (x r)⁻¹ * τ' (x r) else τ' (x r))).det := by
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have e : (M.map i).det = i M.det := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl
    rw [e]
    exact isUnitIn_mono hle (isUnitIn_map i hdet)
  exact hSubm π' R' (composeList [tor', q']) τ' x ε a' hIsPt hgood hsub' hnz hτ' hmv' hkeep hradτ htr hx hdetU

end Desingularization.SemistableReduction.BallFamilies
