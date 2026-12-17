import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorSeries
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TotalDegreeTruncation
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameChangeMatrix
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameRelationSeries
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.AdditivePolynomials.PivotBasis Desingularization.LogResolution.AdditivePolynomials.WoundFrameReduction Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius MvPolynomial

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ}

theorem isReduction_linearSubst (Q : Matrix (Fin m) (Fin m) (normValuationSubring H)) (g : MvPolynomial (Fin m) H)
    (Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField H)) (hR : Desingularization.NonarchimedeanAnalysis.IsReduction (g : MvPowerSeries (Fin m) H) Gb) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((linearSubst (Q.map (normValuationSubring H).subtype) g : MvPolynomial (Fin m) H) : MvPowerSeries (Fin m) H)
      (linearSubst (Q.map (IsLocalRing.residue (normValuationSubring H))) Gb) := by
  obtain ⟨Gt, h1, h2⟩ := exists_lift_of_isReduction hR
  have e1 : linearSubst (Q.map (normValuationSubring H).subtype) g = map (normValuationSubring H).subtype (linearSubst Q Gt) := by rw [map_linearSubst, h1]
  have e2 : linearSubst (Q.map (IsLocalRing.residue (normValuationSubring H))) Gb = map (IsLocalRing.residue (normValuationSubring H)) (linearSubst Q Gt) := by
    rw [map_linearSubst, h2]
  rw [e1, e2]
  intro I
  exact ⟨coeff I (linearSubst Q Gt), by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem residueFieldMap_comp {E K S : Type u} [NormedField E] [IsUltrametricDist E] [NormedField K] [IsUltrametricDist K]
    [NormedField S] [IsUltrametricDist S] (T : E →+* K) (hT : ∀ x, ‖T x‖ = ‖x‖) (g : K →+* S)
    (hg : ∀ x, ‖g x‖ = ‖x‖) :
    residueFieldMap (g.comp T) (fun x => by rw [RingHom.comp_apply, hg, hT]) = (residueFieldMap g hg).comp (residueFieldMap T hT) := by
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [RingHom.comp_apply, residueFieldMap_residue, residueFieldMap_residue, residueFieldMap_residue]
  rfl

theorem spanMap_image_map {κ R S : Type u} [Field κ] [Field R] [CommRing S] (φ : κ →+* R) (ψ : R →+* S) {m : ℕ}
    (J : Set (MvPolynomial (Fin m) κ)) : WoundFrames.spanMap ψ (map φ '' J) = WoundFrames.spanMap (ψ.comp φ) J := by
  show Submodule.span S (map ψ '' (map φ '' J)) = Submodule.span S (map (ψ.comp φ) '' J)
  rw [Set.image_image]
  congr 2
  funext G
  rw [map_map]

theorem isWound_of_spanMap_eq_linearSubst {E Kb S M1 : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField Kb] [IsUltrametricDist Kb] [CharP Kb p] [NormedField S] [IsUltrametricDist S] [CharP S p]
    [NormedField M1] [IsUltrametricDist M1] [CharP M1 p]
    (T : E →+* Kb) (hT : ∀ x, ‖T x‖ = ‖x‖) (g' : Kb →+* S) (hg' : ∀ x, ‖g' x‖ = ‖x‖)
    (f' : M1 →+* S) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
    {j e n : ℕ} (u : Fin j → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (b : Fin e → Kb)
    (hub : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => T (u a)) b))
    (zK : Fin n → Kb) (hzK : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zK) (zM : Fin n → M1) (hzM : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zM)
    (hzS : ∀ i, g' (zK i) = f' (zM i)) (hzS' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => f' (zM i)))
    {m : ℕ} (J : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))) (J' : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M1)))
    (hJ : TotalDegreeBounded J) (hJ' : TotalDegreeBounded J') (Qb : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField S)) (hQ : IsLowerUnitriangular Qb)
    (hext : WoundFrames.spanMap (residueFieldMap f' hf') J' =
      linearSubst Qb '' WoundFrames.spanMap (residueFieldMap (g'.comp T) (fun x => by rw [RingHom.comp_apply, hg', hT])) J) :
    IsWound J → IsWound J' := by
  intro hw
  haveI := charP_normResidueField (E := E) p
  haveI := charP_normResidueField (E := Kb) p
  haveI := charP_normResidueField (E := M1) p
  have woundTransfer := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.woundTransferUnitriangular (p := p)
  set φ := residueFieldMap T hT with hφ
  have hPB1 := isPBasis_residue_pBasisInValuationSubring p hu
  have hPB2 := isPBasis_residue_pBasisInValuationSubring p hub
  have heq : (Sum.elim (fun s => φ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)))
      (fun i => IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hub (Sum.inr i)))) =
      fun i => IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hub i) := by
    funext i; rcases i with s | i
    · show φ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)) = IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hub (Sum.inl s))
      rw [hφ, residueFieldMap_residue]
      rfl
    · rfl
  have hPBK := isPBasis_residue_pBasisInValuationSubring p hzK
  have hPBK0 : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => (RingHom.id (Desingularization.NonarchimedeanAnalysis.NormResidueField Kb)) (IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hzK s)))
      (Fin.elim0 : Fin 0 → Desingularization.NonarchimedeanAnalysis.NormResidueField Kb)) := by
    have := isPBasis_residue_pBasisInValuationSubring p (isOrthonormalPBasis_sumElim_empty zK hzK)
    convert this using 1
    funext i; rcases i with s | i
    · rfl
    · exact i.elim0
  have hJ1 : TotalDegreeBounded (map φ '' J) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameTensorEstimates.totalDegreeBounded_image_map φ hJ
  have hs1 := woundTransfer (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Desingularization.NonarchimedeanAnalysis.NormResidueField Kb) (Desingularization.NonarchimedeanAnalysis.NormResidueField Kb) φ (RingHom.id _) j n e 0 m
    (fun s => IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p hu s)) (fun s => IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hzK s))
    (fun i => IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hub (Sum.inr i))) Fin.elim0 J (map φ '' J) 1
    hPB1 (by rw [heq]; exact hPB2) hPBK hPBK0 hJ hJ1 ⟨fun a => Matrix.one_apply_eq a, fun a l h => Matrix.one_apply_ne (ne_of_lt h)⟩
    (by
      rw [spanMap_image_map, RingHom.id_comp]
      have : (linearSubst (1 : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Kb)) : _ →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Kb] _) = AlgHom.id _ _ := by
        apply MvPolynomial.algHom_ext; intro a
        rw [linearSubst_X]; simp [Matrix.one_apply, apply_ite C]
      rw [this]; exact (Set.image_id _).symm)
  have hPBM := isPBasis_residue_pBasisInValuationSubring p hzM
  have hResiduePBasis := isPBasis_residue_pBasisInValuationSubring p (isOrthonormalPBasis_sumElim_empty _ hzS')
  have hPBS1 : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => residueFieldMap g' hg' (IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hzK s)))
      (Fin.elim0 : Fin 0 → Desingularization.NonarchimedeanAnalysis.NormResidueField S)) := by
    convert hResiduePBasis using 1
    funext i; rcases i with s | i
    · show residueFieldMap g' hg' (IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hzK s)) = IsLocalRing.residue (normValuationSubring S) _
      rw [residueFieldMap_residue]
      congr 1
      exact Subtype.ext (hzS s)
    · exact i.elim0
  have hPBS2 : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (Sum.elim (fun s => residueFieldMap f' hf' (IsLocalRing.residue (normValuationSubring M1) (pBasisInValuationSubring p hzM s)))
      (Fin.elim0 : Fin 0 → Desingularization.NonarchimedeanAnalysis.NormResidueField S)) := by
    convert hResiduePBasis using 1
    funext i; rcases i with s | i
    · show residueFieldMap f' hf' (IsLocalRing.residue (normValuationSubring M1) (pBasisInValuationSubring p hzM s)) = IsLocalRing.residue (normValuationSubring S) _
      rw [residueFieldMap_residue]
      rfl
    · exact i.elim0
  have hs2 := woundTransfer (Desingularization.NonarchimedeanAnalysis.NormResidueField Kb) (Desingularization.NonarchimedeanAnalysis.NormResidueField M1) (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (residueFieldMap g' hg') (residueFieldMap f' hf') n n 0 0 m
    (fun s => IsLocalRing.residue (normValuationSubring Kb) (pBasisInValuationSubring p hzK s)) (fun s => IsLocalRing.residue (normValuationSubring M1) (pBasisInValuationSubring p hzM s))
    Fin.elim0 Fin.elim0 (map φ '' J) J' Qb hPBK hPBS1 hPBM hPBS2 hJ1 hJ' hQ
    (by rw [hext, spanMap_image_map, hφ, ← residueFieldMap_comp])
  exact hs2.1 (hs1.1 hw)

end

section
open Filter Topology

theorem norm_vecMul_le {K : Type u} [NormedField K] [IsUltrametricDist K] {m : ℕ} (x : Fin m → K)
    (A : Matrix (Fin m) (Fin m) K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : ∀ k, ‖x k‖ ≤ a)
    (hA : ∀ k l, ‖A k l‖ ≤ b) (l : Fin m) : ‖Matrix.vecMul x A l‖ ≤ a * b := by
  simp only [Matrix.vecMul, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hx k) (hA k l) (norm_nonneg _) ha

theorem norm_vecMul_inv_le_of_isFrameDistLE {Kb M1 : Type u} [NormedField Kb] [IsUltrametricDist Kb] [NormedField M1]
    [IsUltrametricDist M1] {m : ℕ} (K1 : Subfield Kb) (f : K1 →+* M1) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (TM : Matrix (Fin m) (Fin m) Kb) (Bm : Matrix (Fin m) (Fin m) M1)
    (hBN : ∀ r : ℝ, 1 < r → ∃ N : Matrix (Fin m) (Fin m) K1, IsUnit N.det ∧ IsFrameDistLE (N.map f) Bm r ∧
      IsFrameDistLE (N.map K1.subtype) TM r)
    (v : Fin m → K1) (w : Fin m → Kb) (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀) (hw : ∀ l, ‖w l‖ ≤ ρ₀)
    (hv : (fun l => (v l : Kb)) = Matrix.vecMul w TM) (l : Fin m) :
    ‖Matrix.vecMul (fun k => f (v k)) Bm⁻¹ l‖ ≤ ρ₀ := by
  have key : ∀ r : ℝ, 1 < r → ‖Matrix.vecMul (fun k => f (v k)) Bm⁻¹ l‖ ≤ ρ₀ * r * r := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith
    obtain ⟨N, hNu, h1, h2⟩ := hBN r hr
    set y : Fin m → K1 := Matrix.vecMul v N⁻¹ with hy
    have hyK : (fun k => (y k : Kb)) = Matrix.vecMul w (TM * (N.map K1.subtype)⁻¹) := by
      rw [← Matrix.vecMul_vecMul, ← hv, inv_map_eq_map_inv _ N hNu]
      funext k
      simp only [hy, Matrix.vecMul, dotProduct, Matrix.map_apply, Subfield.coe_subtype]
      push_cast
      rfl
    have hyb : ∀ k, ‖y k‖ ≤ ρ₀ * r := fun k => by
      have := norm_vecMul_le w (TM * (N.map K1.subtype)⁻¹) hρ₀ hr0 hw (fun a b => (h2 a b).2) k
      have e : ‖y k‖ = ‖(y k : Kb)‖ := rfl
      rw [e, show (y k : Kb) = (fun k => (y k : Kb)) k from rfl, hyK]
      exact this
    have hvy : (fun k => f (v k)) = Matrix.vecMul (fun k => f (y k)) (N.map f) := by
      have : v = Matrix.vecMul y N := by
        rw [hy, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N hNu, Matrix.vecMul_one]
      funext k
      rw [this]
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rw [hvy, Matrix.vecMul_vecMul]
    exact norm_vecMul_le _ _ (mul_nonneg hρ₀ hr0) hr0 (fun k => by rw [hf]; exact hyb k)
      (fun a b => (h1 a b).1) l
  have ht : Tendsto (fun r : ℝ => ρ₀ * r * r) (𝓝[>] 1) (𝓝 (ρ₀ * 1 * 1)) :=
    ((continuous_const.mul continuous_id).mul continuous_id).continuousWithinAt.tendsto
  rw [mul_one, mul_one] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => key r hr)

end

section
theorem map_frameLinearForms_of_isUnit_det {K L : Type u} [NormedField K] [NormedField L] (φ : K →+* L) {m M1 : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (a : Matrix (Fin M1) (Fin m) K) (hM : IsUnit M.det) (j : Fin m ⊕ Fin M1) :
    MvPowerSeries.map φ (frameLinearForms M a j) = frameLinearForms (M.map φ) (a.map φ) j := by
  have hinv : (M.map φ)⁻¹ = M⁻¹.map φ := inv_map_eq_map_inv φ M hM
  have hX : ∀ l : Fin m, MvPowerSeries.map φ (frameCoordInl (M1 := M1) l : MvPowerSeries (Fin m ⊕ Fin M1) K) = frameCoordInl l := by
    intro l; unfold frameCoordInl; split_ifs <;> simp
  rcases j with l | r
  · simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, MvPowerSeries.map_C, hX, hinv, Matrix.map_apply]
  · simp only [frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, hX, hinv,
      Matrix.map_apply]
end

section
theorem norm_coeff_map_le_one {σ : Type} {K L : Type u} [NormedField K] [NormedField L] (φ : K →+* L)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (A : MvPowerSeries σ K) (h : ∀ I, ‖MvPowerSeries.coeff I A‖ ≤ 1)
    (I : σ →₀ ℕ) : ‖MvPowerSeries.coeff I (MvPowerSeries.map φ A)‖ ≤ 1 := by
  rw [MvPowerSeries.coeff_map, hφ]; exact h I

noncomputable def residueNormOfMatrices {κ H : Type u} [Field κ] [NormedField H] (m nf M1 : ℕ) (hm : 0 < m)
    (fp : Fin nf → MvPolynomial (Fin m ⊕ Fin M1) κ) (A : Matrix (Fin M1) (Fin m) H) (B : Matrix (Fin m) (Fin m) H)
    (al₂ : κ →+* MvPowerSeries (Fin m ⊕ Fin M1) H) (x : MvPowerSeries (Fin m) H) : ℝ :=
  ⨅ q : {q : (Fin nf → MvPowerSeries (Fin m) H) × MvPowerSeries (Fin m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2},
    Desingularization.NonarchimedeanAnalysis.supNorm (x + ∑ i, q.1.1 i * restrictYZero (MvPolynomial.eval₂ al₂ (frameLinearForms B A) (fp i)) +
      q.1.2 * (MvPowerSeries.X ⟨0, hm⟩ - 1))

theorem residueNorm_eq_residueNormOfMatrices {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]
    (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (x : MvPowerSeries (Fin F.m) H) :
    residueNorm F τ B al₂ x = residueNormOfMatrices F.m F.nf F.M1 F.m_pos F.f (F.a.map τ) B al₂ x := rfl

theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this
end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem existsAmbientFrame : ExistsAmbientFrame.{u} p := by
  intro E Kb _ _ _ _ _ _ κ _ F T K'' Kc j e e' u'' s b alc ze θ g hIb hwd hON hRel hze hrow hT hsph hP hu
    hus hTu hKc htK halc hs0 hlk hmon hco hev hder hcl1 hsep1 haK1 happ M1 _ _ _ _ f Bm hf hsphM himm hBt hBd hBN
  classical
  haveI : CharP Kb p := charP_of_injective_ringHom T.injective p
  have hPB := orthonormalPBasis_properties (p := p)
  let K1 : Subfield Kb := Kc ⊔ Subfield.closure {θ}
  have hK''c : ∀ x ∈ K'', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K'' ≤ K'' ⊔ Subfield.closure (Set.range s)) hx)
  have hsc : ∀ i, s i ∈ Kc := fun i => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range s) ≤ K'' ⊔ _) (Subfield.subset_closure ⟨i, rfl⟩))
  have hKc1 : Kc ≤ K1 := le_sup_left
  have hK''1 : K'' ≤ K1 := fun x hx => hKc1 (hK''c x hx)
  have hP1 : ∀ x ∈ F.P, T x ∈ K1 := fun x hx => hK''1 (hP x hx)
  let zS : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u'' a : Kb)) s i, by
    rcases i with a | a
    · exact hK''c _ (u'' a).2
    · exact hsc a⟩
  obtain ⟨hzS, hG⟩ := hPB.2.2.1 Kb K'' Kc j e u'' s zS hu hus hKc (fun i => rfl)
  let z : Fin (j + e) → Kc := zS ∘ finSumFinEquiv.symm
  have hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z := isOrthonormalPBasis_comp_equiv finSumFinEquiv.symm zS hzS
  have hzc : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z i : Kb)) :=
    isOrthonormalPBasis_comp_equiv finSumFinEquiv.symm (Sum.elim (fun a => (u'' a : Kb)) s) hus
  have hz1 := hPB.2.1 Kb Kc K1 (j + e) z hKc1 hz hzc hsep1
  let z1 : Fin (j + e) → K1 := fun i => ⟨z i, hKc1 (z i).2⟩
  haveI : CharP K1 p := (RingHom.charP_iff K1.subtype K1.subtype_injective p).2 inferInstance
  have hzM := hPB.2.2.2 K1 M1 f (Fin (j + e)) z1 hf hz1 hsphM himm
  obtain ⟨S, _, _, _, f', g', hf', hg', hcomm, hopbS⟩ :=
    existsAmalgamationOrthoPBasis (p := p) K1 M1 Kb f K1.subtype (j + e) z1 (fun x => ⟨hf x, rfl⟩) hz1 hzM hzc
  have hcz : ∀ x : K1, f' (f x) = g' (x : Kb) := fun x => RingHom.congr_fun hcomm x
  haveI : CharP S p := charP_of_injective_ringHom g'.injective p
  set τ : E →+* S := g'.comp T with hτdef
  have hτ : ∀ x, ‖τ x‖ = ‖x‖ := fun x => by rw [hτdef, RingHom.comp_apply, hg', hT]
  have hT0 : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hTM0 : ∀ a, T (F.M a a) ≠ 0 := fun a => (map_ne_zero T).2 (hT0 a)
  have hBd' : ∀ a, Bm a a = f ⟨T (F.M a a), hP1 _ (F.diag a).1⟩ := fun a => hBd a _ rfl
  have hBm0 : ∀ a, Bm a a ≠ 0 := fun a => by
    rw [hBd']; exact (map_ne_zero f).2 fun h => hTM0 a (congrArg Subtype.val h)
  have uB : IsUnit Bm.det := Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius.isUnit_det_of_lowerTriangular Bm hBm0 hBt
  have uM : IsUnit (F.M.map T).det := isUnit_det_map_of_lowerTriangular T F.M hT0 F.tri
  have hBN' : ∀ r : ℝ, 1 < r → ∃ N : Matrix (Fin F.m) (Fin F.m) K1, (∀ a, N a a ≠ 0) ∧
      (∀ a l, a < l → N a l = 0) ∧ IsFrameDistLE (N.map f) Bm r ∧ IsFrameDistLE (N.map K1.subtype) (F.M.map T) r :=
    fun r hr => by
    obtain ⟨N, hNt, hNd, h1, h2⟩ := hBN r hr
    exact ⟨N, fun a h => hTM0 a (by rw [← hNd a, h]; rfl), hNt, h1, h2⟩
  have hW : IsFrameDistLE ((F.M.map T).map g') (Bm.map f') 1 := by
    refine isFrameDistLE_one_of_forall_one_lt fun r hr => ?_
    have hr0 : 0 < r := by linarith
    have hr' : 1 < Real.sqrt r := by rw [Real.lt_sqrt (by norm_num)]; simpa using hr
    obtain ⟨N, hNd, hNt, hN1, hN2⟩ := hBN' (Real.sqrt r) hr'
    have uNf : IsUnit (N.map f).det := isUnit_det_map_of_lowerTriangular f N hNd hNt
    have uNs : IsUnit (N.map K1.subtype).det := isUnit_det_map_of_lowerTriangular K1.subtype N hNd hNt
    have w1 := (isFrameDistLE_map_iff f' hf' _ _ uNf uB _).2 hN1
    have w2 := (isFrameDistLE_map_iff g' hg' _ _ uNs uM _).2 hN2
    have e0 : (N.map f).map f' = (N.map K1.subtype).map g' := by
      ext a l; simp [hcz]
    rw [e0] at w1
    have uNg : IsUnit ((N.map K1.subtype).map g').det :=
      Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius.isUnit_det_of_lowerTriangular _ (fun a => by simpa using hNd a) (fun a l h => by simp [hNt a l h])
    have := isFrameDistLE_trans_mul (Real.sqrt_nonneg r) (Real.sqrt_nonneg r) uNg (isFrameDistLE_symm w2) w1
    rwa [Real.mul_self_sqrt hr0.le] at this
  let ψP : F.P →+* M1 := f.comp ((T.comp F.P.subtype).codRestrict K1 (fun x => hP1 x x.2))
  have hperf : ∀ x ∈ ψP.fieldRange, ∃ y ∈ ψP.fieldRange, y ^ p = x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, hy, hyp⟩ := F.perf a a.2
    exact ⟨ψP ⟨y, hy⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, by
      rw [← map_pow]; congr 1; exact Subtype.ext hyp⟩
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ ψP.fieldRange, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := F.onto r hr
    refine ⟨ψP ⟨x, hx⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
    show ‖f _‖ = r
    rw [hf]; show ‖T x‖ = r; rw [hT, hxr]
  have hBdP : ∀ a, Bm a a ∈ ψP.fieldRange ∧ Bm a a ≠ 0 := fun a =>
    ⟨by rw [hBd']; exact RingHom.mem_fieldRange.2 ⟨⟨F.M a a, (F.diag a).1⟩, rfl⟩, hBm0 a⟩
  have halc1 : ∀ c, alc c ∈ K1 := fun c => hKc1 (halc c).1
  let alK : κ →+* K1 := alc.codRestrict K1 halc1
  let al' : κ →+* M1 := f.comp alK
  have hal' : ∀ c, ‖al' c‖ ≤ 1 := fun c => by
    show ‖f (alK c)‖ ≤ 1
    rw [hf]; exact (halc c).2
  let a' : Matrix (Fin F.M1) (Fin F.m) M1 := fun r l => f ⟨T (F.a r l), haK1 r l⟩
  have ht_row' : ∀ i (l : Fin F.m), (l : ℕ) ≠ 0 → a' (F.tIdx i) l = 0 := fun i l hl => by
    show f ⟨T (F.a (F.tIdx i) l), _⟩ = 0
    have : (⟨T (F.a (F.tIdx i) l), haK1 _ l⟩ : K1) = 0 := Subtype.ext (by
      show T (F.a (F.tIdx i) l) = 0
      rw [F.t_row i l hl, map_zero])
    rw [this, map_zero]
  have hs0_t' : ∀ i, ∃ i', al' (F.s0 i) = a' (F.tIdx i') ⟨0, F.m_pos⟩ := by
    intro i
    obtain ⟨i', hi'⟩ := F.s0_t i
    refine ⟨i', ?_⟩
    show f (alK (F.s0 i)) = f ⟨T (F.a (F.tIdx i') ⟨0, F.m_pos⟩), _⟩
    congr 1
    apply Subtype.ext
    show alc (F.s0 i) = T (F.a (F.tIdx i') ⟨0, F.m_pos⟩)
    rw [hs0, hi']
  have hB00 : Bm ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩ = 1 := by
    rw [hBd']
    have : (⟨T (F.M ⟨0, F.m_pos⟩ ⟨0, F.m_pos⟩), hP1 _ (F.diag _).1⟩ : K1) = 1 :=
      Subtype.ext (by show T (F.M _ _) = 1; rw [F.M00, map_one])
    rw [this, map_one]
  obtain ⟨rl, hrl1, hrl⟩ := hlk
  let ρ₀ : ℝ := max F.ρ rl
  have hρ₀0 : 0 ≤ ρ₀ := le_max_of_le_right ((norm_nonneg _).trans (hrl 0))
  have hρ₀1 : ρ₀ < 1 := max_lt F.ρ_lt hrl1
  let e₀ : Fin F.m := ⟨0, F.m_pos⟩
  have hM0 : ∀ l, F.M e₀ l = (Pi.single e₀ (1 : E) : Fin F.m → E) l := by
    intro l
    by_cases hl : l = e₀
    · subst hl; rw [Pi.single_eq_same]; exact F.M00
    · rw [Pi.single_eq_of_ne hl]
      exact F.tri _ _ (by
        have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
        show (0 : ℕ) < l; omega)
  have hsK : ∀ (l0 l : Fin F.m), (((Pi.single l0 (1 : K1) : Fin F.m → K1) l : K1) : Kb) =
      (Pi.single l0 (1 : Kb) : Fin F.m → Kb) l := fun l0 l => by
    by_cases h : l = l0
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsM : ∀ (l0 l : Fin F.m), f ((Pi.single l0 (1 : K1) : Fin F.m → K1) l) =
      (Pi.single l0 (1 : M1) : Fin F.m → M1) l := fun l0 l => by
    by_cases h : l = l0
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let row1 : Fin F.e'' → Fin F.m → K1 := fun b => Sum.elim (fun l0 => (Pi.single l0 1 : Fin F.m → K1))
    (fun r l => (⟨T (F.a r l), haK1 r l⟩ : K1)) (F.ssIdx b)
  let v : Fin F.e'' → Fin F.m → K1 := fun b => row1 b - alK (F.ss b) • (Pi.single e₀ 1 : Fin F.m → K1)
  have hvK : ∀ b l, (v b l : Kb) = (Sum.elim (fun l0 => (Pi.single l0 (1 : Kb) : Fin F.m → Kb))
      (fun r l => T (F.a r l)) (F.ssIdx b)) l - alc (F.ss b) * (Pi.single e₀ (1 : Kb) : Fin F.m → Kb) l := by
    intro b l
    simp only [v, row1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Subfield.coe_sub, Subfield.coe_mul, hsK]
    rcases F.ssIdx b with l0 | r
    · simp only [Sum.elim_inl, hsK]; rfl
    · rfl
  have hvM : ∀ b, (fun l => f (v b l)) = Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1)) (fun r => a' r)
      (F.ssIdx b) - al' (F.ss b) • (Pi.single e₀ 1 : Fin F.m → M1) := by
    intro b; funext l
    simp only [v, row1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hsM]
    rcases F.ssIdx b with l0 | r
    · simp only [Sum.elim_inl, hsM]; rfl
    · rfl
  let w : Fin F.e'' → Fin F.m → Kb := fun b l =>
    T (ze b l) + (T (F.al (F.ss b)) - alc (F.ss b)) * (Pi.single e₀ (1 : Kb) : Fin F.m → Kb) l
  have hw : ∀ b l, ‖w b l‖ ≤ ρ₀ := fun b l => by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hT]; exact (hze b l).trans (le_max_left _ _)
    · rw [norm_mul]
      have h1 : ‖T (F.al (F.ss b)) - alc (F.ss b)‖ ≤ rl := by rw [norm_sub_rev]; exact hrl _
      have h2 : ‖(Pi.single e₀ (1 : Kb) : Fin F.m → Kb) l‖ ≤ 1 := by
        by_cases h : l = e₀
        · subst h; simp
        · rw [Pi.single_eq_of_ne h]; simp
      calc _ ≤ rl * 1 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
        _ ≤ ρ₀ := by rw [mul_one]; exact le_max_right _ _
  have hv : ∀ b, (fun l => (v b l : Kb)) = Matrix.vecMul (w b) (F.M.map T) := by
    intro b
    funext l
    have h1 := congrFun (hrow b) l
    have h2 := congrArg T h1
    rw [RingHom.map_vecMul] at h2
    have h2' : T ((Sum.elim (fun l => (Pi.single l 1 : Fin F.m → E)) (fun r => F.a r) (F.ssIdx b) -
        F.al (F.ss b) • (Pi.single ⟨0, F.m_pos⟩ 1 : Fin F.m → E)) l) =
        Matrix.vecMul (fun k => T (ze b k)) (F.M.map T) l := h2
    have hvs : ∀ (c : Kb) (A : Matrix (Fin F.m) (Fin F.m) Kb) l,
        Matrix.vecMul (c • (Pi.single e₀ (1 : Kb))) A l = c * A e₀ l := by
      intro c A l; simp [Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul]
    have hrow0 : ∀ l, (F.M.map T) e₀ l = (Pi.single e₀ (1 : Kb) : Fin F.m → Kb) l := by
      intro l
      rw [Matrix.map_apply, hM0]
      by_cases h : l = e₀
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have e1 : Matrix.vecMul (w b) (F.M.map T) l = Matrix.vecMul (fun k => T (ze b k)) (F.M.map T) l +
        (T (F.al (F.ss b)) - alc (F.ss b)) * (Pi.single e₀ (1 : Kb) : Fin F.m → Kb) l := by
      have : w b = (fun k => T (ze b k)) + (T (F.al (F.ss b)) - alc (F.ss b)) • (Pi.single e₀ (1 : Kb)) := by
        funext k; simp [w, smul_eq_mul]
      rw [this, Matrix.add_vecMul, Pi.add_apply, hvs, hrow0]
    rw [e1, ← h2', hvK]
    simp only [show (⟨0, F.m_pos⟩ : Fin F.m) = e₀ from rfl]
    rcases hs : F.ssIdx b with l0 | r
    · simp only [Sum.elim_inl, map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : l = l0
      · subst h; by_cases h' : l = e₀
        · subst h'; simp
        · simp [Pi.single_eq_of_ne h']
      · by_cases h' : l = e₀
        · subst h'; simp [Pi.single_eq_of_ne h]; ring
        · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    · simp only [Sum.elim_inr, map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h' : l = e₀
      · subst h'; simp
      · simp [Pi.single_eq_of_ne h']
  let ze' : Fin F.e'' → Fin F.m → M1 := fun b => Matrix.vecMul (fun k => f (v b k)) Bm⁻¹
  have hze' : ∀ b l, ‖ze' b l‖ ≤ ρ₀ := fun b l =>
    norm_vecMul_inv_le_of_isFrameDistLE K1 f hf (F.M.map T) Bm (fun r hr => by
      obtain ⟨N, hNd, hNt, h1, h2⟩ := hBN' r hr
      exact ⟨N, Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius.isUnit_det_of_lowerTriangular N hNd hNt, h1, h2⟩) (v b) (w b) ρ₀ hρ₀0 (hw b) (hv b) l
  have hrow' : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin F.m → M1)) (fun r => a' r) (F.ssIdx b) -
      al' (F.ss b) • (Pi.single e₀ 1 : Fin F.m → M1) = Matrix.vecMul (ze' b) Bm := by
    intro b
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Bm uB, Matrix.vecMul_one, hvM]
  let z1M : Fin (j + e) → M1 := fun i => f (z1 i)
  let F'₀ : FrobeniusFiniteFrame p M1 κ := shiftedFrame F ψP.fieldRange hperf honto z1M hzM Bm hBdP hBt hB00 al' hal' a' ht_row'
    hs0_t' ρ₀ hρ₀0 hρ₀1 ze' hze' hrow' F.dg ∅
  let Ib' : Set (MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField M1)) := {Gb | Gb.totalDegree ≤ F.dg ∧
    ∃ G : MvPowerSeries (Fin F.m) M1, CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ F'₀.MemIdealRelationsAtZeroWithUnit G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb}
  let F' : FrobeniusFiniteFrame p M1 κ := shiftedFrame F ψP.fieldRange hperf honto z1M hzM Bm hBdP hBt hB00 al' hal' a' ht_row'
    hs0_t' ρ₀ hρ₀0 hρ₀1 ze' hze' hrow' F.dg Ib'
  have hI' : F'.ReducedIdealEqWithUnit := fun Gb => Iff.rfl
  have hON' : F'.PreservesOrthonormalWithUnit f' := orthonormalXZeroEqOneOfIsometry p M1 κ F' (sphericallyComplete_top hsphM) S f' hf'
  have hON1 : F.PreservesOrthonormalWithUnit τ := hON S τ hτ
  have hMτ : (F.M.map T).map g' = F.M.map τ := by rw [Matrix.map_map]; rfl
  rw [hMτ] at hW
  let Q : Matrix (Fin F.m) (Fin F.m) S := (F.M.map τ) * (Bm.map f')⁻¹
  let Q' : Matrix (Fin F.m) (Fin F.m) S := (Bm.map f') * (F.M.map τ)⁻¹
  have hQ1 : ∀ a l, ‖Q a l‖ ≤ 1 := fun a l => (hW a l).1
  have hQ2 : ∀ a l, ‖Q' a l‖ ≤ 1 := fun a l => (hW a l).2
  let QO : Matrix (Fin F.m) (Fin F.m) (normValuationSubring S) := fun a l => ⟨Q a l, mem_normValuationSubring_iff.2 (hQ1 a l)⟩
  let QO' : Matrix (Fin F.m) (Fin F.m) (normValuationSubring S) := fun a l => ⟨Q' a l, mem_normValuationSubring_iff.2 (hQ2 a l)⟩
  have hQO : QO.map (normValuationSubring S).subtype = Q := Matrix.ext fun _ _ => rfl
  have hQO' : QO'.map (normValuationSubring S).subtype = Q' := Matrix.ext fun _ _ => rfl
  let Qb : Matrix (Fin F.m) (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField S) := QO.map (IsLocalRing.residue (normValuationSubring S))
  let Qb' : Matrix (Fin F.m) (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField S) := QO'.map (IsLocalRing.residue (normValuationSubring S))
  have uMτ : IsUnit (F.M.map τ).det := isUnit_det_map_of_lowerTriangular τ F.M hT0 F.tri
  have uBf : IsUnit (Bm.map f').det := isUnit_det_map_of_lowerTriangular f' Bm hBm0 hBt
  have hdiagS : ∀ a, (F.M.map τ) a a = (Bm.map f') a a := fun a => by
    simp only [Matrix.map_apply]; rw [hBd', hcz]; rfl
  have hUT : IsLowerUnitriangular Q := isLowerUnitriangular_mul_inv_of_diag_eq (isLowerTriangular_map F.tri τ) (isLowerTriangular_map hBt f') hdiagS
    (fun a => (map_ne_zero f').2 (hBm0 a))
  have hQb : IsLowerUnitriangular Qb := by
    refine ⟨fun a => ?_, fun a l h => ?_⟩
    · have : QO a a = 1 := Subtype.ext (hUT.1 a)
      show IsLocalRing.residue (normValuationSubring S) (QO a a) = 1
      rw [this, map_one]
    · have : QO a l = 0 := Subtype.ext (hUT.2 a l h)
      show IsLocalRing.residue (normValuationSubring S) (QO a l) = 0
      rw [this, map_zero]
  have hQQ : Q' * Q = 1 := by
    show (Bm.map f') * (F.M.map τ)⁻¹ * ((F.M.map τ) * (Bm.map f')⁻¹) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.M.map τ)⁻¹, Matrix.nonsing_inv_mul _ uMτ, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ uBf]
  have hQQO : QO' * QO = 1 := by
    have h1 : (QO' * QO).map (normValuationSubring S).subtype = (1 : Matrix (Fin F.m) (Fin F.m) (normValuationSubring S)).map (normValuationSubring S).subtype := by
      rw [Matrix.map_mul, hQO', hQO, hQQ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.ext fun a l => Subtype.ext (congrFun (congrFun h1 a) l)
  have hQbb : Qb' * Qb = 1 := by
    show QO'.map _ * QO.map _ = 1
    rw [← Matrix.map_mul, hQQO, Matrix.map_one _ (map_zero _) (map_one _)]
  have hamap : F'.a.map f' = F.a.map τ := by
    ext r l
    show f' (f ⟨T (F.a r l), _⟩) = g' (T (F.a r l))
    rw [hcz]
  have hal'τ : ∀ c, f' (F'.al c) = g' (alc c) := fun c => by
    show f' (f (alK c)) = g' (alc c)
    rw [hcz]; rfl
  have hlkS : ∀ c, ‖τ (F.al c) - f' (F'.al c)‖ ≤ rl := fun c => by
    rw [hal'τ, hτdef, RingHom.comp_apply, ← map_sub, hg', norm_sub_rev]; exact hrl c
  have hclose : ∀ {E' : Type u} [NormedField E'] [IsUltrametricDist E'] (Fr : FrobeniusFiniteFrame p E' κ) (τ₁ : E' →+* S)
      (hτ₁ : ∀ y, ‖τ₁ y‖ = ‖y‖) (al0 : κ → S), (∀ c, ‖τ₁ (Fr.al c) - al0 c‖ ≤ rl) →
      ∃ r : ℝ, r < 1 ∧ ∀ c (J : Fin Fr.m →₀ ℕ),
        ‖MvPowerSeries.coeff J (restrictYZero (MvPowerSeries.map τ₁ (Fr.alT c)) - MvPowerSeries.C (al0 c))‖ ≤ r := by
    intro E' _ _ Fr τ₁ hτ₁ al0 hl
    obtain ⟨r, hr1, hr⟩ := exists_norm_coeff_restrictYZero_map_sub_lt_one Fr τ₁ hτ₁
    refine ⟨max r rl, max_lt hr1 hrl1, fun c J => ?_⟩
    have e : restrictYZero (MvPowerSeries.map τ₁ (Fr.alT c)) - MvPowerSeries.C (al0 c) =
        (restrictYZero (MvPowerSeries.map τ₁ (Fr.alT c)) - MvPowerSeries.C (τ₁ (Fr.al c))) +
          MvPowerSeries.C (τ₁ (Fr.al c) - al0 c) := by
      rw [map_sub]; ring
    rw [e, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hr c J) ?_)
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact hl c
    · rw [norm_zero]; exact (norm_nonneg _).trans (hl c)
  have hamap' : a'.map f' = F.a.map τ := hamap
  have hR12 : ∀ (B : Matrix (Fin F.m) (Fin F.m) S) (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) S)
      (x : MvPowerSeries (Fin F.m) S), residueNorm F' f' B al₂ x = residueNorm F τ B al₂ x := fun B al₂ x => by
    show residueNormOfMatrices F.m F.nf F.M1 F.m_pos F.f (a'.map f') B al₂ x =
      residueNormOfMatrices F.m F.nf F.M1 F.m_pos F.f (F.a.map τ) B al₂ x
    rw [hamap']
  have hcmp1 : ∀ g : MvPolynomial (Fin F.m) S,
      F'.residueNormModXZeroSubOne f' ((linearSubst Q g : MvPolynomial (Fin F.m) S) : MvPowerSeries (Fin F.m) S) ≤
        F.residueNormModXZeroSubOne τ (g : MvPowerSeries (Fin F.m) S) := fun g => by
    obtain ⟨r, hr1, hr⟩ := hclose F' f' hf' (fun c => τ (F.al c)) (fun c => by rw [norm_sub_rev]; exact hlkS c)
    have h := residueNorm_linearSubst_le F τ hτ (Bm.map f') (isLowerTriangular_map hBt f') (fun a => (hdiagS a).symm) hQ1
      ((MvPowerSeries.map f').comp F'.alT)
      (fun i => by
        show MvPowerSeries.map f' (F'.alT (F'.s0 i)) =
          (MvPowerSeries.C (τ (F.al (F.s0 i))) : MvPowerSeries (Fin F'.m ⊕ Fin F'.M1) S)
        rw [F'.alT_s0 i, MvPowerSeries.map_C]
        congr 1
        show f' (F'.al (F.s0 i)) = g' (T (F.al (F.s0 i)))
        rw [hal'τ, hs0])
      (fun b => by
        rw [← hamap']
        show MvPowerSeries.map f' (F'.alT (F'.ss b)) = frameLinearForms (F'.M.map f') (F'.a.map f') (F'.ssIdx b)
        rw [F'.alT_ss b, map_frameLinearForms_of_isUnit_det f' F'.M F'.a uB (F'.ssIdx b)])
      (fun c I => by
        exact norm_coeff_map_le_one f' hf' (F'.alT c) (F'.alT_le c) I)
      ⟨r, hr1, hr⟩ g
    exact ((residueNormModXZeroSubOne_eq_residueNorm_map F' f' _).trans (hR12 _ _ _)).trans_le h
  have uM0 : IsUnit F.M.det := Desingularization.LogResolution.AdditivePolynomials.ShrinkingRadius.isUnit_det_of_lowerTriangular F.M hT0 F.tri
  have hcmp2 : ∀ g : MvPolynomial (Fin F.m) S,
      F.residueNormModXZeroSubOne τ ((linearSubst Q' g : MvPolynomial (Fin F.m) S) : MvPowerSeries (Fin F.m) S) ≤
        F'.residueNormModXZeroSubOne f' (g : MvPowerSeries (Fin F.m) S) := fun g => by
    obtain ⟨r, hr1, hr⟩ := hclose F τ hτ (fun c => f' (F'.al c)) hlkS
    have h := residueNorm_linearSubst_le F' f' hf' (F.M.map τ) (isLowerTriangular_map F.tri τ) (fun a => hdiagS a) hQ2
      ((MvPowerSeries.map τ).comp F.alT)
      (fun i => by
        show MvPowerSeries.map τ (F.alT (F.s0 i)) =
          (MvPowerSeries.C (f' (F'.al (F.s0 i))) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) S)
        rw [F.alT_s0 i, MvPowerSeries.map_C]
        congr 1
        show g' (T (F.al (F.s0 i))) = f' (F'.al (F.s0 i))
        rw [hal'τ]; exact congrArg g' (hs0 i).symm)
      (fun b => by
        show MvPowerSeries.map τ (F.alT (F.ss b)) = frameLinearForms (F.M.map τ) (a'.map f') (F.ssIdx b)
        rw [hamap', F.alT_ss b, map_frameLinearForms_of_isUnit_det τ F.M F.a uM0 (F.ssIdx b)])
      (fun c I => by
        exact norm_coeff_map_le_one τ hτ (F.alT c) (F.alT_le c) I)
      ⟨r, hr1, hr⟩ g
    exact ((residueNormModXZeroSubOne_eq_residueNorm_map F τ _).trans (hR12 _ _ _).symm).trans_le h
  have hsubsI : ∀ (P : Matrix (Fin F.m) (Fin F.m) (normValuationSubring S)) (g : MvPolynomial (Fin F.m) S),
      (∀ α, ‖g.coeff α‖ ≤ 1) → ∀ α, ‖(linearSubst (P.map (normValuationSubring S).subtype) g).coeff α‖ ≤ 1 := by
    intro P g hg α
    obtain ⟨gt, hgt⟩ := exists_map_subtype_eq_of_norm_coeff_le_one g hg
    rw [← hgt, ← map_linearSubst, coeff_map]
    exact mem_normValuationSubring_iff.1 (coeff α (linearSubst P gt)).2
  have hV : WoundFrames.spanMap (residueFieldMap τ hτ) F.Ibar ≤ (WoundFrames.spanMap (residueFieldMap f' hf') Ib').comap (linearSubst Qb).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Gb, hGb, rfl⟩
    obtain ⟨g0, hg1, hgd, hgr, hgR⟩ := exists_lift_of_mem_reducedIdeal F hIb τ hτ Gb hGb
    have hR := isReduction_linearSubst QO g0 _ hgR
    rw [hQO] at hR
    exact mem_spanMap_reducedIdeal_of_residueNorm_lt_one F' hI' f' hf' hON' (linearSubst Q g0) (by rw [← hQO]; exact hsubsI QO g0 hg1)
      ((ResidualIndependence.PivotBasisDehomogenization.totalDegree_linearSubst_le _ _).trans hgd) ((hcmp1 g0).trans_lt hgr) _ hR
  have hV' : WoundFrames.spanMap (residueFieldMap f' hf') Ib' ≤ (WoundFrames.spanMap (residueFieldMap τ hτ) F.Ibar).comap (linearSubst Qb').toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Gb, hGb, rfl⟩
    obtain ⟨g0, hg1, hgd, hgr, hgR⟩ := exists_lift_of_mem_reducedIdeal F' hI' f' hf' Gb hGb
    have hR := isReduction_linearSubst QO' g0 _ hgR
    rw [hQO'] at hR
    exact mem_spanMap_reducedIdeal_of_residueNorm_lt_one F hIb τ hτ hON1 (linearSubst Q' g0) (by rw [← hQO']; exact hsubsI QO' g0 hg1)
      ((ResidualIndependence.PivotBasisDehomogenization.totalDegree_linearSubst_le _ _).trans hgd) ((hcmp2 g0).trans_lt hgr) _ hR
  have hext : ((WoundFrames.spanMap (residueFieldMap f' hf') Ib' : Submodule (Desingularization.NonarchimedeanAnalysis.NormResidueField S) (MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField S))) :
      Set (MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField S))) = linearSubst Qb '' WoundFrames.spanMap (residueFieldMap τ hτ) F.Ibar := by
    ext x
    constructor
    · intro hx
      refine ⟨linearSubst Qb' x, hV' hx, ?_⟩
      show linearSubst Qb (linearSubst Qb' x) = x
      rw [linearSubst_linearSubst, hQbb, linearSubst_one]
    · rintro ⟨y, hy, rfl⟩
      exact hV hy
  have hJ : TotalDegreeBounded F.Ibar := ⟨F.dg, fun G hG => ((hIb G).1 hG).1⟩
  have hJ' : TotalDegreeBounded Ib' := ⟨F.dg, fun G hG => hG.1⟩
  have hWd : IsWound Ib' := isWound_of_spanMap_eq_linearSubst T hT g' hg' f' hf' F.u F.opb b hTu (fun i => (z1 i : Kb)) hzc z1M hzM
    (fun i => (hcz (z1 i)).symm) hopbS F.Ibar Ib' hJ hJ' Qb hQb hext hwd
  refine ⟨F', rfl, fun a l => rfl, fun r l => RingHom.mem_fieldRange.2 ⟨_, rfl⟩,
    fun c => RingHom.mem_fieldRange.2 ⟨_, rfl⟩, fun a => ?_, hI', hWd⟩
  exact RingHom.mem_fieldRange.2 ⟨_, (hBd' a).symm⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsAmbientFrame (p : ℕ) [Fact p.Prime] : ExistsAmbientFrame.{u} p := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame.existsAmbientFrame

theorem limitFrameDatumWoundStable (p : ℕ) [Fact p.Prime] : LimitFrameDatumWoundStable.{u} p := limitFrameDatumWoundStable_of_existsAmbientFrame p (existsAmbientFrame p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
