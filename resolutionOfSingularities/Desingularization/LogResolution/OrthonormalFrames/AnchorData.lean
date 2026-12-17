import Desingularization.LogResolution.OrthonormalFrames.SeparableTail
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.DeckTransformations.AnchorData

section
variable (k : Type u) [Field k] (p : ℕ)

def ExistsAnchor : Prop :=
  ∀ (K P₀ : Type u) [Field K] [Algebra k K] [NormedField P₀] [IsUltrametricDist P₀] [Algebra k P₀]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι₀ : K →ₐ[k] P₀) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S₀ : TangentModelData p ι₀ t j) (κ : QuotientKind) (w₀ β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀),
    (∀ g, ‖ι₀ g‖ = v g) → CardLtResidueField (Set.range ι₀) → ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P₀ → S₀.HasNormDetectingFibers →
    HasFiberCloseToConstant k p S₀ s e' → IsQuotientCoordinates S₀ hj κ w₀ β₀ →
    ∃ (a' : ℕ) (kst : Subfield K) (hle : ∀ c ∈ kst, c ∈ S₀.M) (e0 e'' : ℕ) (s0 : Fin e0 → kst)
      (ss : Fin e'' → kst) (sg0 : Fin e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀) (al0 : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P₀) (ρ : ℝ),
      ρ < 1 ∧
      kst = Subfield.closure ((Set.range fun c : G.kap => (c : K) ^ p ^ a') ∪ Set.range fun i => (s0 i : K)) ∧
      (∀ i, ∃ (i' : Fin G.e) (m : Fin n), (m : ℕ) < j ∧ (s0 i : K) = G.s i' ∧ t m = G.s i') ∧
      e'' = s + e' - max j s ∧
      (∀ b : Fin e'', ∃ m : Fin n, (m : ℕ) = max j s + b ∧ (ss b : K) = t m ^ p ^ a') ∧
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧ (∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)) ∧ (∀ c, CoeffNormLeOne (al0 c)) ∧ (∀ b, al0 (ss b) = sg0 b) ∧
      (∀ c : kst, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(c : K), hle _ c.2⟩ - baseToAll hj (subst w₀ (al0 c))) ≤ ρ) ∧
      (∀ i, S₀.Φ ⟨(s0 i : K), hle _ (s0 i).2⟩ = baseToAll hj (subst w₀ (al0 (s0 i)))) ∧
      ∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(ss b : K), hle _ (ss b).2⟩ - baseToAll hj (subst w₀ (sg0 b))) ≤ ρ

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

structure AnchorData {v : Valuation K ℝ≥0} (G : GroundField p K v) (s e' : ℕ) (hj : j ≤ n) (S₀ : TangentModelData p ι t j)
    (w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  a' : ℕ
  kst : Subfield K
  hle : ∀ c ∈ kst, c ∈ S₀.M
  e0 : ℕ
  e'' : ℕ
  s0 : Fin e0 → kst
  ss : Fin e'' → kst
  sg0 : Fin e'' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  al0 : kst →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  ρ : ℝ
  ρ_lt : ρ < 1
  kst_eq : kst = Subfield.closure ((Set.range fun c : G.kap => (c : K) ^ p ^ a') ∪ Set.range fun i => (s0 i : K))
  s0_eq : ∀ i, ∃ (i' : Fin G.e) (m : Fin n), (m : ℕ) < j ∧ (s0 i : K) = G.s i' ∧ t m = G.s i'
  e''_eq : e'' = s + e' - max j s
  ss_eq : ∀ b : Fin e'', ∃ m : Fin n, (m : ℕ) = max j s + b ∧ (ss b : K) = t m ^ p ^ a'
  pbst : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)
  fin : ∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤
  sg0_int : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sg0 b) ∧ CoeffNormLeOne (sg0 b)
  al0_int : ∀ c, CoeffNormLeOne (al0 c)
  al0_ss : ∀ b, al0 (ss b) = sg0 b
  lnk : ∀ c : kst, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ ⟨(c : K), hle _ c.2⟩ - baseToAll hj (subst w₀ (al0 c))) ≤ ρ
  lnk_s0 : ∀ i, S₀.Φ ⟨(s0 i : K), hle _ (s0 i).2⟩ = baseToAll hj (subst w₀ (al0 (s0 i)))

theorem nonempty_anchorData_of_existsAnchor [IsUltrametricDist P] (hA : ExistsAnchor k p) {v : Valuation K ℝ≥0} {G : GroundField p K v} {s e' j : ℕ}
    {hj : j ≤ n} {S₀ : TangentModelData p ι t j} {κ : QuotientKind} {w₀ β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : ∀ g, ‖ι g‖ = v g)
    (hsm : CardLtResidueField (Set.range ι)) (hF : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hJ : S₀.HasNormDetectingFibers) (h3 : HasFiberCloseToConstant k p S₀ s e')
    (hst : IsQuotientCoordinates S₀ hj κ w₀ β₀) : Nonempty (AnchorData G s e' hj S₀ w₀) := by
  obtain ⟨a', kst, hle, e0, e'', s0, ss, sg0, al0, ρ, hρ, hkst, hs0, he'', hss, hpb, hfin, hsg, hal, hals,
    hlnk, hlnk0, -⟩ := hA K P v G ι n t s e' j hj S₀ κ w₀ β₀ hv hsm hF hsj hbig hJ h3 hst
  exact ⟨⟨a', kst, hle, e0, e'', s0, ss, sg0, al0, ρ, hρ, hkst, hs0, he'', hss, hpb, hfin, hsg, hal, hals, hlnk,
    hlnk0⟩⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

noncomputable def baseToAllSubst (hj : j ≤ n) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  (AnalyticFrames.BlockHomogeneity.includeBaseAlgHom hj).toRingHom.comp (MvPowerSeries.substAlgHom (R := P) hs).toRingHom

lemma baseToAllSubst_apply (hj : j ≤ n) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAllSubst hj hs g = baseToAll hj (subst w g) := by
  show AnalyticFrames.BlockHomogeneity.includeBaseAlgHom hj (MvPowerSeries.substAlgHom hs g) = _
  rw [AnalyticFrames.BlockHomogeneity.baseToAllHom_apply, MvPowerSeries.substAlgHom_apply]

lemma hasIntegralCoeffs_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst w g) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have h0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0]
  exact fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one ⟨1, hg⟩) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one ⟨1, hg⟩).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg))

lemma hasIntegralCoeffs_baseToAll {hj : j ≤ n} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (baseToAll hj g) := fun I =>
  AnalyticFrames.BlockHomogeneity.norm_coeff_baseToAll_le hj g I 1 zero_le_one hg

lemma coeff_hasseDeriv {σ : Type} [Fintype σ] (I J : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : P)) * coeff (J + I) f := rfl

lemma norm_prod_choose_le_one {σ : Type} [Fintype σ] (I J : σ →₀ ℕ) :
    ‖(∏ s, ((J s + I s).choose (I s) : P))‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _

lemma norm_coeff_hasseDeriv_le {σ : Type} [Fintype σ] (I J : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    ‖coeff J (hasseDeriv I f)‖ ≤ ‖coeff (J + I) f‖ := by
  rw [coeff_hasseDeriv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_prod_choose_le_one I J)

lemma hasseDeriv_sub {σ : Type} [Fintype σ] (I : σ →₀ ℕ) (f g : MvPowerSeries σ P) :
    hasseDeriv I (f - g) = hasseDeriv I f - hasseDeriv I g := by
  ext J
  rw [map_sub, coeff_hasseDeriv, coeff_hasseDeriv, coeff_hasseDeriv, map_sub, mul_sub]

lemma hasseDeriv_baseToAll_eq_zero (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (hI : I ≠ 0) :
    hasseDeriv (Finsupp.mapDomain Subtype.val I) (baseToAll hj g) = 0 := by
  ext J
  rw [coeff_hasseDeriv, AnalyticFrames.BlockHomogeneity.coeff_baseToAll, if_neg, mul_zero, map_zero]
  intro hR
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hI
  have h1 : (J + Finsupp.mapDomain Subtype.val I) a.1 ≠ 0 := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at ha
    omega
  have h2 := hR a.1 (Finsupp.mem_support_iff.2 h1)
  have h3 := a.2
  omega

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {v : Valuation K ℝ≥0} {G : GroundField p K v} {s e' : ℕ}

lemma baseSubfield_eq_adjoin_range (hj : j ≤ n) (t : Fin n → K) :
    baseSubfield k t j = IntermediateField.adjoin k (Set.range fun i : Fin j => t (Fin.castLE hj i)) := by
  unfold baseSubfield
  congr 1
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, i.2, rfl⟩

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (σ : ι₂ ≃ ι₁) {t : ι₁ → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι₁ → Fin p) ≃ (ι₂ → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι₁ → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι₂ → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

lemma isPBasis_sum_elim_tail (hj : j ≤ n) {t : Fin n → K} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i : Fin j => t (Fin.castLE hj i)) (tail t hj)) := by
  let σ : Fin j ⊕ Fin (n - j) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hj))
  have h1 := isPBasis_comp_equiv σ h
  convert h1 using 1
  funext x
  cases x with
  | inl i =>
    simp only [Sum.elim_inl]
    congr 1
  | inr i =>
    simp only [Sum.elim_inr, tail]
    congr 1

variable [IsUltrametricDist P] (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ m) ∧ constantCoeff (w₀ m) = 0) (L : FieldTower S₀ hj w₀ E)
  (A : AnchorData G s e' hj S₀ w₀)

omit [IsUltrametricDist P] in
lemma hasBoundedCoeffs_seriesMap (h : S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S₀.Φ h) := ⟨‖(ι.comp S₀.M.val) h‖, S₀.vc.contr h⟩

include hw in
lemma hasBoundedCoeffs_baseToAll_subst_approxSeriesHom (c : A.kst) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (subst w₀ (A.al0 c))) :=
  ⟨1, hasIntegralCoeffs_baseToAll (hasIntegralCoeffs_subst hw (A.al0_int c))⟩

noncomputable def approxHom : A.kst →+* L.K' :=
  ((L.ξ.comp (((baseToAllSubst hj (hasSubst_of_constantCoeff_zero fun m => (hw m).2)).comp A.al0).codRestrict L.O
    fun c => (L.O_eq _).2 (by rw [RingHom.comp_apply, baseToAllSubst_apply]; exact hasBoundedCoeffs_baseToAll_subst_approxSeriesHom hw A c)))).codRestrict L.K'
    fun c => L.K'_O _ (A.al0 c) ⟨1, A.al0_int c⟩
      (by show baseToAllSubst hj _ (A.al0 c) = _; rw [baseToAllSubst_apply])

lemma approxHom_eq_seriesEmbedding (c : A.kst) (f : L.O) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst w₀ (A.al0 c))) :
    ((approxHom hw L A c : L.K') : E.Q) = L.ξ f := by
  show L.ξ _ = L.ξ f
  congr 1
  apply Subtype.ext
  show baseToAllSubst hj _ (A.al0 c) = _
  rw [baseToAllSubst_apply, hf]

lemma norm_approxHom_le_one (c : A.kst) : ‖((approxHom hw L A c : L.K') : E.Q)‖ ≤ 1 := by
  rw [approxHom_eq_seriesEmbedding hw L A c ⟨_, (L.O_eq _).2 (hasBoundedCoeffs_baseToAll_subst_approxSeriesHom hw A c)⟩ rfl, L.ξ_iso]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hasIntegralCoeffs_baseToAll (hasIntegralCoeffs_subst hw (A.al0_int c)))

lemma norm_pointEmbedding_sub_approxHom_le_radius (c : A.kst) : ‖L.η (c : K) - ((approxHom hw L A c : L.K') : E.Q)‖ ≤ A.ρ := by
  have hb := hasBoundedCoeffs_seriesMap (S₀ := S₀) ⟨(c : K), A.hle _ c.2⟩
  have h1 := L.ξ_L ⟨(c : K), A.hle _ c.2⟩ ⟨_, (L.O_eq _).2 hb⟩ rfl
  have h1' : L.η (c : K) = L.ξ ⟨_, (L.O_eq _).2 hb⟩ := h1.symm
  rw [approxHom_eq_seriesEmbedding hw L A c ⟨_, (L.O_eq _).2 (hasBoundedCoeffs_baseToAll_subst_approxSeriesHom hw A c)⟩ rfl, h1', ← map_sub, L.ξ_iso]
  exact A.lnk c

lemma approxHom_exactBasis (i : Fin A.e0) : ((approxHom hw L A (A.s0 i) : L.K') : E.Q) = L.η (A.s0 i : K) := by
  rw [approxHom_eq_seriesEmbedding hw L A (A.s0 i) ⟨_, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap ⟨(A.s0 i : K), A.hle _ (A.s0 i).2⟩)⟩ (A.lnk_s0 i)]
  exact L.ξ_L ⟨(A.s0 i : K), A.hle _ (A.s0 i).2⟩ ⟨_, (L.O_eq _).2 (hasBoundedCoeffs_seriesMap ⟨(A.s0 i : K), A.hle _ (A.s0 i).2⟩)⟩ rfl

omit [IsUltrametricDist P] in
lemma subground_le_subfield : A.kst ≤ G.kap := by
  intro x hx
  rw [A.kst_eq] at hx
  refine (Subfield.closure_le (t := G.kap)).2 ?_ hx
  rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
  · exact pow_mem c.2 _
  · obtain ⟨i', m, -, h1, -⟩ := A.s0_eq i
    show (A.s0 i : K) ∈ G.kap
    rw [h1]
    exact (G.s i').2

omit [IsUltrametricDist P] in
lemma pow_frobeniusExp_mem_subground (c : K) (hc : c ∈ G.kap) : c ^ p ^ A.a' ∈ A.kst := by
  rw [A.kst_eq]
  exact Subfield.subset_closure (Or.inl ⟨⟨c, hc⟩, rfl⟩)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {v : Valuation K ℝ≥0} {G : GroundField p K v} {s e' : ℕ}

omit [IsUltrametricDist P] in
lemma coeff_restrictToFiber {Q : Type u} [CommRing Q] (F : MvPowerSeries (Fin n) Q) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff I (restrictToFiber (j := j) F) = coeff (Finsupp.mapDomain Subtype.val I) F := rfl

def raiseExponent {Q : Type u} [NormedField Q] [Algebra k Q] {η : K →ₐ[k] Q} (S : TangentModelData p η t j) (a : ℕ) :
    TangentModelData p η t j :=
  { S with
    a := S.a + a
    pow_mem := fun g => by
      rw [pow_add, pow_mul]
      exact pow_mem (S.pow_mem g) _ }

omit [IsUltrametricDist P] in
lemma isQuotientCoordinates_raiseExponent {Q : Type u} [NormedField Q] [Algebra k Q] {η : K →ₐ[k] Q} {S : TangentModelData p η t j} {κ : QuotientKind}
    {w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (a : ℕ) (h : IsQuotientCoordinates S hj κ w β) : IsQuotientCoordinates (raiseExponent S a) hj κ w β :=
  ⟨h.quot, h.tow, h.fac, h.sep, h.sepE⟩

theorem fiberCloseToConstant_raiseExponent (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ m) ∧ constantCoeff (w₀ m) = 0) (hsj : s ≤ j) (L : FieldTower S₀ hj w₀ E)
    (Y : TaylorData L) (A : AnchorData G s e' hj S₀ w₀) : HasFiberCloseToConstant k p (raiseExponent Y.S A.a') s e' := by
  have hρ0 : 0 ≤ A.ρ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans (A.lnk 0)
  refine ⟨A.ρ, A.ρ_lt, fun b hb hbe hjb => ?_⟩
  have hmax : max j s = j := max_eq_left hsj
  have hb'' : s + b - j < A.e'' := by rw [A.e''_eq, hmax]; omega
  obtain ⟨m, hm, hss⟩ := A.ss_eq ⟨s + b - j, hb''⟩
  have hm' : m = ⟨s + b, hb⟩ := Fin.ext (by rw [hm, hmax]; simp only; omega)
  set c : A.kst := A.ss ⟨s + b - j, hb''⟩ ^ p ^ Y.S.a with hc
  have hcK : t ⟨s + b, hb⟩ ^ p ^ (raiseExponent Y.S A.a').a = (c : K) := by
    rw [hc, SubmonoidClass.coe_pow, hss, hm', ← pow_mul, ← pow_add]
    show t ⟨s + b, hb⟩ ^ p ^ (Y.S.a + A.a') = _
    rw [Nat.add_comm Y.S.a A.a']
  set h₀ : S₀.M := ⟨(c : K), A.hle _ c.2⟩ with hh₀
  have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S₀.Φ h₀ - baseToAll hj (subst w₀ (A.al0 c))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_seriesMap h₀) (hasBoundedCoeffs_baseToAll_subst_approxSeriesHom hw A c)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 fun I => ?_
  rw [map_sub, coeff_C, coeff_restrictToFiber]
  by_cases hI : I = 0
  · rw [if_pos hI, hI, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, (raiseExponent Y.S A.a').vc.const]
    show ‖L.η (t ⟨s + b, hb⟩ ^ p ^ (raiseExponent Y.S A.a').a) - L.η (t ⟨s + b, hb⟩ ^ p ^ (raiseExponent Y.S A.a').a)‖ ≤ A.ρ
    rw [sub_self, norm_zero]
    exact hρ0
  · rw [if_neg hI, sub_zero]
    have hbH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv (Finsupp.mapDomain Subtype.val I) (S₀.Φ h₀)) :=
      ⟨‖(ι.comp S₀.M.val) h₀‖, fun J => (norm_coeff_hasseDeriv_le _ J _).trans (S₀.vc.contr h₀ _)⟩
    have key : coeff (Finsupp.mapDomain Subtype.val I)
        ((raiseExponent Y.S A.a').Φ ⟨t ⟨s + b, hb⟩ ^ p ^ (raiseExponent Y.S A.a').a, (raiseExponent Y.S A.a').pow_mem _⟩) =
        L.ξ ⟨_, (L.O_eq _).2 hbH⟩ :=
      Y.Φ_eq h₀ ⟨_, (raiseExponent Y.S A.a').pow_mem _⟩ _ ⟨_, (L.O_eq _).2 hbH⟩ hcK rfl
    rw [key, L.ξ_iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (hasseDeriv (Finsupp.mapDomain Subtype.val I) (S₀.Φ h₀)) ≤ A.ρ
    have e : hasseDeriv (Finsupp.mapDomain Subtype.val I) (S₀.Φ h₀) =
        hasseDeriv (Finsupp.mapDomain Subtype.val I) (S₀.Φ h₀ - baseToAll hj (subst w₀ (A.al0 c))) := by
      rw [hasseDeriv_sub, hasseDeriv_baseToAll_eq_zero hj _ I hI, sub_zero]
    rw [e]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun J =>
      (norm_coeff_hasseDeriv_le _ J _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hD _)).trans (A.lnk c)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {v : Valuation K ℝ≥0} {G : GroundField p K v} {s e' : ℕ}

noncomputable def baseSetting [IsUltrametricDist P] (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p) (hv : ∀ g, ‖ι g‖ = v g)
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ m) ∧ constantCoeff (w₀ m) = 0) (L : FieldTower S₀ hj w₀ E) (Y : TaylorData L)
    (hB : ∀ h ∈ baseSubfield k t j, L.η h ∈ L.K') (hs : Y.TangentMapIsometricSurjective) (ha : Y.ActsCompatibly) (hg : Y.HasGroundApproximation) (A : AnchorData G s e' hj S₀ w₀) :
    UltrametricSetting p L.η n 0 j where
  B₀ := baseSubfield k t j
  P₀ := (E.i : P →+* E.Q).fieldRange
  K' := L.K'
  KK := L.KK
  P₀_k c := ⟨algebraMap k P c, by simp⟩
  P₀_perf := by
    rintro _ ⟨a, rfl⟩
    haveI := hbig.ac
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a hp
    exact ⟨(E.i : P →+* E.Q) z, ⟨z, rfl⟩, by rw [← map_pow, hz]⟩
  P₀_onto r hr := by
    obtain ⟨a, ha⟩ := hbig.onto r hr
    exact ⟨(E.i : P →+* E.Q) a, ⟨a, rfl⟩, by simpa [E.iso] using ha⟩
  le₁ := by
    rintro _ ⟨a, rfl⟩
    exact L.le₁ a
  le₂ := L.le₂
  B₀_le := hB
  L_le := Y.L_le
  sph := L.sph
  closed := Y.closed
  small := L.small
  u := L.u
  opb := L.opb
  ε := Y.ε
  opbK := Y.opbK
  taylor := Y.taylor
  constantCoeff_taylor := Y.constantCoeff_taylor
  taylor_ambientCoords := Y.taylor_ambientCoord
  norm_coeff_taylor_le := Y.norm_coeff_taylor_le
  Φ := Y.Φ
  vc := Y.vc
  taylor_map_eq_subst := Y.taylor_pointEmbedding
  st := Y.st'
  st_eq := Y.st_eq
  st_iso := hs.st_iso
  st_surj := hs.st_surj
  act := ha.act
  grB := hg.grB
  prim := hg.prim
  l := j
  tb := fun i => t (Fin.castLE hj i)
  B0_eq := baseSubfield_eq_adjoin_range hj t
  an :=
    { kap := G.kap
      e := G.e
      s := G.s
      pb := G.pb
      fg := G.fg
      kap_triv := fun c hc hc0 => by
        show ‖L.η c‖ = 1
        rw [Y.iso, hv, G.triv c hc hc0, NNReal.coe_one]
      a := A.a'
      kst := A.kst
      e0 := A.e0
      e'' := A.e''
      s0 := A.s0
      ss := A.ss
      pbst := A.pbst
      fin := A.fin
      triv := fun c hc hc0 => by
        show ‖L.η c‖ = 1
        rw [Y.iso, hv, G.triv c (subground_le_subfield A hc) hc0, NNReal.coe_one]
      al := approxHom hw L A
      al_le := norm_approxHom_le_one hw L A
      al_s0 := approxHom_exactBasis hw L A
      ρ := A.ρ
      ρ0 := A.ρ
      ρ_lt := A.ρ_lt
      ρ0_lt := A.ρ_lt
      al_ss := fun b => norm_pointEmbedding_sub_approxHom_le_radius hw L A (A.ss b)
      al_lnk := norm_pointEmbedding_sub_approxHom_le_radius hw L A
      kapq_le := pow_frobeniusExp_mem_subground A
      kst_le_kap := subground_le_subfield A }
  s0_mem := fun i => by
    obtain ⟨i', m, hm, h1, h2⟩ := A.s0_eq i
    exact ⟨⟨m, hm⟩, by rw [h1, ← h2]; rfl⟩

noncomputable def settingWithHull [IsUltrametricDist P] (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p) (hv : ∀ g, ‖ι g‖ = v g)
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w₀ m) ∧ constantCoeff (w₀ m) = 0) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (L : FieldTower S₀ hj w₀ E)
    (Y : TaylorData L) (hB : ∀ h ∈ baseSubfield k t j, L.η h ∈ L.K') (hs : Y.TangentMapIsometricSurjective) (ha : Y.ActsCompatibly) (hg : Y.HasGroundApproximation)
    (A : AnchorData G s e' hj S₀ w₀) (Z : Y.OriginHull) (hI : Z.HasNormIndependentCoordinates) : SettingWithHull p L.η n 0 j (n - j) where
  toUltrametricSetting := baseSetting hbig hp hv hw L Y hB hs ha hg A
  big := E.big
  trd := trivial
  nK := (Nat.add_sub_cancel' hj).symm
  ysep := ⟨tail t hj, isPBasis_sum_elim_tail hj hpb⟩
  H := Z.H
  lift := Z.lift
  lift_int := Z.lift_int
  lift_L := Z.lift_L
  lift_st := Z.lift_st
  indep := hI

variable [IsUltrametricDist P]

noncomputable def descentLevel {κ : QuotientKind} {β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hp : 0 < p) (hv : ∀ g, ‖ι g‖ = v g)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (hsj : s ≤ j) (hsm : CardLtResidueField (Set.range ι)) (h3 : HasFiberCloseToConstant k p S₀ s e')
    (J₀ : S₀.HasNormDetectingFibers) (st₀ : IsQuotientCoordinates S₀ hj κ w₀ β₀) (L : FieldTower S₀ hj w₀ E)
    (Y : TaylorData L) (hs : Y.TangentMapIsometricSurjective) (ha : Y.ActsCompatibly) (hg : Y.HasGroundApproximation) (A : AnchorData G s e' hj S₀ w₀) (Z : Y.OriginHull) (hI : Z.HasNormIndependentCoordinates)
    (hC : Z.HasCountablePointClasses) (hJ : Y.S.HasNormDetectingFibers) (hst : IsQuotientCoordinates Y.S hj κ Y.w Y.β') (W : Y.SmoothModelHull) : DescentLevel p L.η t j hj κ where
  P₀ := P
  instNormedFieldBaseField := inferInstance
  um := inferInstance
  instAlgebraBaseField := inferInstance
  big₀ := hbig
  ι₀ := ι
  iso₀ := fun h => (Y.iso h).symm
  S₀ := S₀
  J₀ := J₀
  w₀ := w₀
  β₀ := β₀
  st₀ := st₀
  i₀ := E.i
  T := settingWithHull hbig hp hv st₀.quot.1 hpb L Y (pointEmbedding_mem_baseField L st₀) hs ha hg A Z hI
  cnt := hC
  P₀_eq := fun _ => Iff.rfl
  B₀_eq := rfl
  O := L.O
  O_eq := L.O_eq
  ξ := L.ξ
  ξ_iso := L.ξ_iso
  ξ_C := L.ξ_C
  ξ_L := L.ξ_L
  K'_O := L.K'_O
  K'_imm := L.K'_imm
  u_eq := L.u_eq
  Kj := L.Kj
  KKj := L.KKj
  Kj_eq := L.Kj_eq
  Kj_sph := L.Kj_sph
  uj := L.uj
  uj_eq := L.uj_eq
  opbj := L.opbj
  KKj_closed := L.KKj_closed
  Kj_le := L.Kj_le
  O_le := L.O_le
  KK_eq := L.KK_eq
  εj := L.εj
  εj_eq := L.εj_eq
  opbKj := L.opbKj
  ζ := L.ζ
  ζ_add := L.ζ_add
  ζ_mul := L.ζ_mul
  ζ_iso := L.ζ_iso
  ζ_C := L.ζ_C
  ζ_O := L.ζ_O
  ζ_dense := L.ζ_dense
  S := raiseExponent Y.S A.a'
  M_eq := Y.M_eq
  Φ_eq := Y.Φ_eq
  J := hJ
  tayj := Y.tayj
  tayj_c := Y.tayj_c
  tayj_ε := Y.tayj_ε
  tayj_le := Y.tayj_le
  c := Y.c
  c_int := Y.c_int
  taylor_eq_subst_coordSeries_taylorCompleted := Y.taylor_eq_subst_coordChange
  w := Y.w
  β' := Y.β'
  st := isQuotientCoordinates_raiseExponent A.a' hst
  w_eq := Y.w_eq
  tay' := Y.tay'
  tay'_c := Y.tay'_c
  tay'_u := Y.tay'_u
  tay'_le := Y.tay'_le
  tay'_eq := Y.tay'_eq
  Hj := W.Hj
  Hj_over := W.Hj_over
  hull_matrix_compatible := W.norm_le_supN_of_norm_le
  sF := s
  eF := e'
  small₀ := hsm
  fiberCloseToConstantBase := h3
  fiberCloseToConstant := fiberCloseToConstant_raiseExponent st₀.quot.1 hsj L Y A
  l_eq := rfl
  tb_eq := fun _ => rfl
  kst_le := A.hle
  kst_eq := A.kst_eq
  e''_eq := A.e''_eq
  ss_eq := A.ss_eq
  sg0 := A.sg0
  sg0_int := A.sg0_int
  al0 := A.al0
  al0_int := A.al0_int
  al0_ss := A.al0_ss
  al0_lnk := A.lnk
  al_eq := fun c f hf => approxHom_eq_seriesEmbedding st₀.quot.1 L A c f hf

omit [IsUltrametricDist P] in
lemma cardLtResidueField_range_pointEmbedding (L : FieldTower S₀ hj w₀ E) (Y : TaylorData L) : CardLtResidueField (Set.range L.η) :=
  ⟨(Cardinal.mk_le_mk_of_subset (by rintro _ ⟨h, rfl⟩; exact Y.L_le h)).trans_lt L.small.1, L.small.2⟩

end
end Desingularization.LogResolution.DeckTransformations.AnchorData

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.AnchorData

theorem normalFormExists_of_existsAnchor {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : HullsExistAfterExtension k p) (hF : FieldDataExists k p) (hL : TaylorDataExists k p) (hT : TaylorDataTransportsState k p) (hU : EveryLayerTangentSurjective k p)
    (hA : EveryAdmissibleLayerActs k p) (hG : EveryLayerHasExpansion k p) (hJ : HullAtLevelExists k p) (h0 : HullAtZeroExists k p) (hI : EveryOriginHullIndependent k p)
    (hAn : ExistsAnchor k p) : NormalFormExists k p := by
  intro K P _ _ _ _ _ v G η _ _ hn hsm n t s e' j hj S κ hfr hsj hbig hSJ hH3 hst hdf
  obtain ⟨w, β, hst⟩ := hst
  have hsm' : Cardinal.mk (Set.range η) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := hsm
  obtain ⟨E₁, hE₁⟩ := hH K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst
  obtain ⟨E, e, he, hc, ⟨L⟩⟩ := hF K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E₁
  obtain ⟨Y⟩ := hL K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L
  have hhul := hE₁ E e he hc
  obtain ⟨hYJ, hYst⟩ := hT K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst hdf E L Y
  have hs := hU K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y
  have ha := hA K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y hYst
  have hg := hG K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y
  obtain ⟨W⟩ := hJ K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y hhul
  obtain ⟨Z, hC⟩ := h0 K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y hhul
  have hind := hI K P v G η n t s e' j hj S κ w β hn hfr hsj hbig hSJ hsm' hH3 hst E L Y W Z
  obtain ⟨A⟩ := nonempty_anchorData_of_existsAnchor hAn hn hsm hfr hsj hbig hSJ hH3 hst
  exact ⟨E.Q, inferInstance, inferInstance, inferInstance, L.η,
    descentLevel hbig (Fact.out : p.Prime).pos hn hfr.sep hsj hsm hH3 hSJ hst L Y hs ha hg A Z hind hC hYJ hYst W,
    fun g => (Y.iso g).trans (hn g), cardLtResidueField_range_pointEmbedding L Y, rfl, rfl, rfl, id, fun h _ => h⟩

end Desingularization.LogResolution.DeckTransformations
