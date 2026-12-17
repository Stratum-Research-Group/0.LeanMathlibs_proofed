import Desingularization.SemistableReduction.DerivationLifting.TaylorCoefficientEmbeddingFormula
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} [hp : Fact p.Prime] [CharP k p] {η : K →ₐ[k] P} {t : Fin n → K}
  {hj : j + 1 ≤ n} {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W} [CharP Z.E.Q p]
  {T : TangentSetting p (Z.E.i.comp η) n 1 (j + 1)}

lemma toPowerSeries_injective {F : OrthonormalFlagFrame T} {U : AnalyticFrames.FrameSetting k p (Z.E.i.comp η) (j + 1)} (hU : U.DerivedFrom T F) (a b : U.OO)
    (h : hU.e a = hU.e b) : a = b := by
  have h1 := (hU.e_iso (a - b)).2
  rw [map_sub, h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)

theorem nonempty_formalGaFlow_of_not_isVisible (hV : ¬ W.IsVisible) (hT : Z.IsTangentSettingAt T) {F : OrthonormalFlagFrame T}
    {U : AnalyticFrames.FrameSetting k p (Z.E.i.comp η) (j + 1)} (hU : U.DerivedFrom T F)
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p)
    (hact : ∀ g : Z.E.Q ≃ₐ[k] Z.E.Q, IsIsometryFixing (Set.range fun h => Z.E.i (η h)) g →
      ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q),
        (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
        (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ h, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor ⟨_, T.L_le h⟩)) = T.taylor ⟨_, T.L_le h⟩) ∧
        (∀ i, subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.st i)) = subst T.st (σ i)) ∧
        ∀ (x : T.KK) (c : Y.T.K'), (c : _) = η (lastInitialCoord t hj) → (x : Z.E.Q) = Z.κ c →
          subst τ (map (g : Z.E.Q →+* Z.E.Q) (T.taylor x)) - C (g x) = T.taylor x - C (x : Z.E.Q))
    (hnn : ∀ (N : ℕ) (CC : Subring Z.E.Q), (CC : Set Z.E.Q) ⊆ T.adjoinClosure →
      (∀ g, Z.E.i (η g) ∈ CC) → (∀ y ∈ T.adjoinClosure, y ^ p ^ N ∈ CC) →
      AnalyticFrames.NullArcsHaveConstantResidue (Z.E.i.comp η) {z | ∃ c ∈ T.K', z = c ^ p ^ N} CC) :
    Nonempty (AnalyticFrames.FormalGaFlow U) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have hf : TaylorCoeffEmbeddingFormula hT := taylorInLastVariable_comp_coeffEmbedding_eq_flowHom hT tt htt hdec
  have hAA : ∀ y : U.AA, (y : Z.E.Q) ∈ T.adjoinClosure := fun y => by rw [← hU.AA]; exact y.2
  have hfac := fun y : U.AA => exists_isIterativeAt_of_mem_adjoinClosure hT hf y (hAA y)
  let incl : U.AA →+* T.KK :=
    { toFun := fun y => ⟨y, (hfac y).1⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  let ψ : U.AA →+* PowerSeries Z.E.Q := (PowerSeries.map T.KK.subtype).comp ((taylorInLastVariable hT).comp incl)
  have hcoeff : ∀ y m, PowerSeries.coeff m (ψ y) =
      ((PowerSeries.coeff m (taylorInLastVariable hT (incl y)) : T.KK) : Z.E.Q) := fun y m => by
    simp [ψ, PowerSeries.coeff_map]
  have hmem : ∀ y n, PowerSeries.coeff n (ψ y) ∈ U.AA ∧ ‖PowerSeries.coeff n (ψ y)‖ ≤ ‖(y : Z.E.Q)‖ :=
    fun y n => ⟨by rw [hcoeff, ← SetLike.mem_coe, hU.AA]; exact (hfac y).2.2 n,
      by rw [hcoeff]; exact norm_coeff_taylorInLastVariable_le hT (incl y) n⟩
  have hu1 : ∀ i, ‖Y.T.u i‖ ≤ 1 := fun i => (Y.T.opb.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 i
  have hinv : ∀ i m, 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.u i))‖ < 1 := fun i m hm =>
    lt_of_le_of_ne ((W.le _ m).trans (hu1 i)) (fun h => hV ⟨i, m, hm, h⟩)
  have hlast : (tt (Fin.last j) : P) = η (lastInitialCoord t hj) := by rw [htt]; rfl
  have hκs := coeffEmbedding_of_flowHom_eq_C_add_C_mul_X (Z := Z) (tt (Fin.last j)) (W.mv _ hlast)
  have hlam0 : Z.E.i (W.lam : P) ≠ 0 := by
    intro h
    apply W.lam_mem.2
    apply Subtype.ext
    have := Z.E.iso (W.lam : P)
    rw [h, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  have hb0 : (Z.b₀ : Z.E.Q) = Z.κ (W.lam⁻¹) * ((Z.E.i.comp η) (lastInitialCoord t hj) - Z.κ (tt (Fin.last j))) := by
    rw [map_inv₀, coeffEmbedding_slope, hκs, AlgHom.comp_apply, ← hlast]
    field_simp
    ring
  have hbAA : (Z.b₀ : Z.E.Q) ∈ closureOfCoeffFieldAndBase T := by
    rw [hb0]
    exact mul_mem (mem_closureOfCoeffFieldAndBase_of_mem_coeffField _ (coeffEmbedding_mem_coeffField hT _))
      (sub_mem (base_mem_closureOfCoeffFieldAndBase _) (mem_closureOfCoeffFieldAndBase_of_mem_coeffField _ (coeffEmbedding_mem_coeffField hT _)))
  have hbU : (Z.b₀ : Z.E.Q) ∈ U.AA := by rw [← SetLike.mem_coe, hU.AA]; exact hbAA
  have hCoeffMemField : ∀ x : Y.T.K', Z.κ x ∈ U.K' := fun x => (SetLike.ext_iff.1 hU.K' _).2 (coeffEmbedding_mem_coeffField hT x)
  let β : Fin (j + 1) → U.K' := fun i => ⟨Z.κ (tt i), hCoeffMemField _⟩
  refine ⟨⟨ψ, hmem, ?_, ?_, ?_, ?_, β, Fin.last j, ?_, ?_, lastInitialCoord t hj, Z.E.i (W.lam : P), ?_,
    ⟨Z.b₀, hbU⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y
    rw [hcoeff, coeff_zero_taylorInLastVariable]
    rfl
  · intro y l m
    rw [hcoeff ⟨_, (hmem y m).1⟩ l, hcoeff y (l + m)]
    have := congrArg Subtype.val ((hfac y).2.1 l m)
    push_cast at this
    convert this using 4
    apply Subtype.ext
    show PowerSeries.coeff m (ψ y) = _
    rw [hcoeff]
    rfl
  · intro g
    show PowerSeries.map T.KK.subtype (taylorInLastVariable hT ⟨_, T.L_le g⟩) = _
    rw [taylorInLastVariable_base, PowerSeries.map_C]
    rfl
  · intro y hy n hn
    have hy' : (y : Z.E.Q) ∈ T.K' := (SetLike.ext_iff.1 hU.K' _).1 hy
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy'
    have e : incl y = coeffEmbeddingToAmbientField hT x := Subtype.ext hx.symm
    rw [hcoeff, e, coe_coeff_taylorInLastVariable_coeffEmbedding hf]
    refine ⟨hCoeffMemField _, fun hy0 => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (Subtype.ext (by rw [← hx, map_zero]; rfl))
    rw [Z.κ_iso, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hx, Z.κ_iso]
    exact norm_coeff_lt_norm_of_pBasis Y.T.u Y.T.opb W.ψ W.const W.le hinv n hn x hx0
  · intro y
    have hy' : (y : Z.E.Q) ∈ T.K' := (SetLike.ext_iff.1 hU.K' _).1 y.2
    obtain ⟨x, hx⟩ := (SetLike.ext_iff.1 hT.K' _).1 hy'
    obtain ⟨c, hc⟩ := hdec x
    refine ⟨fun I => ⟨Z.κ (c I), hCoeffMemField _⟩, ?_⟩
    apply Subtype.ext
    rw [← hx, hc]
    simp [basisMonomial, β, map_sum, map_prod, map_mul, map_pow]
  · intro i hi
    have hlt : (i : ℕ) < j := by
      have h1 := i.isLt
      have h2 : (i : ℕ) ≠ j := fun h => hi (Fin.ext (by simp [h]))
      omega
    have hmemB : t (Fin.castLE hj i) ∈ adjoinInitial k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj i, by simpa using hlt, rfl⟩
    have hψ := W.apply_base_eq_C (tt i) _ hmemB (htt i)
    show Z.κ (tt i) ∈ (Z.E.i.comp η).fieldRange
    rw [coeffEmbedding_of_flowHom_eq_C (tt i) hψ, htt i]
    exact ⟨t (Fin.castLE hj i), rfl⟩
  · refine ⟨(SetLike.ext_iff.1 hU.P₀ _).2 ((SetLike.ext_iff.1 hT.P₀ _).2
      (Subfield.mem_map.2 ⟨_, W.lam_mem.1, rfl⟩)), hlam0⟩
  · show Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) = (Z.E.i.comp η) (lastInitialCoord t hj) - Z.κ (tt (Fin.last j))
    rw [hκs, AlgHom.comp_apply, ← hlast]
    ring
  · let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
    show ‖(Z.b₀ : Z.E.Q)‖ ≤ 1
    rw [← Z.b₀_eq fX rfl, Z.Z.iso]
    exact le_of_eq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X ())
  · show PowerSeries.map T.KK.subtype (taylorInLastVariable hT ⟨_, (hfac ⟨_, hbU⟩).1⟩) = _
    rw [map_subtype_taylorInLastVariable, lastVariablePartHom_taylor_variableValue hT]
  · intro h hh
    obtain ⟨τ, σ, hτ, hdet, hσ, hσ0, hL, hst, hs⟩ := hact h hh
    obtain ⟨H, hH, he⟩ := hU.act h τ σ hh hτ hdet hσ hσ0 hL hst
    refine ⟨H, σ, hH, ?_⟩
    apply toPowerSeries_injective hU
    have hβK : ((β (Fin.last j) : U.K') : Z.E.Q) ∈ T.KK := T.le₂ (coeffEmbedding_mem_coeffField hT _)
    have hc0 : hU.e (U.jO (U.taylor (β (Fin.last j)) - algebraMap Z.E.Q U.O (β (Fin.last j)))) =
        T.taylor ⟨_, hβK⟩ - C ((β (Fin.last j) : U.K') : Z.E.Q) := by
      rw [map_sub, map_sub, ← U.compat, hU.e_A _ hβK, hU.e_O]
      congr 1
      simp only [Subalgebra.coe_algebraMap]
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, subst_C]
    rw [he, hc0]
    have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun m => (hτ m).2
    rw [map_sub, map_C, ← coe_substAlgHom hτs, map_sub, coe_substAlgHom, subst_C]
    exact hs _ (tt (Fin.last j)) hlast rfl
  · intro N CC hCC hL hpow
    have h1 : (CC : Set Z.E.Q) ⊆ T.adjoinClosure := fun z hz => by rw [← hU.AA]; exact hCC hz
    have h2 : ∀ y ∈ T.adjoinClosure, y ^ p ^ N ∈ CC := fun y hy =>
      hpow ⟨y, by rw [← SetLike.mem_coe, hU.AA]; exact hy⟩
    have := hnn N CC h1 hL h2
    rw [hU.K']
    exact this

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorInLastVariable
