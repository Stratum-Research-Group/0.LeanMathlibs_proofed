import Foliation.AllRanks.Local.Splitting.ChartCoefficients
import Foliation.AllRanks.Local.Splitting.LatticeInterSubspace

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem exists_logDerivative_monomial_of_mem_lattice (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) (θ : Derivation k Ω Ω)
    (hx : ∀ i, ∃ a : Ω, ‖a‖ ≤ 1 ∧ θ (c.monomial i) = a * c.monomial i) :
    ∀ γ ∈ c.lattice, ∃ q : Ω, ‖q‖ ≤ 1 ∧ θ (F.valuePow γ) = q * F.valuePow γ := by
  intro γ hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx' =>
    obtain ⟨l, rfl⟩ := hx'
    exact hx l
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [xpow_zero hF, Derivation.map_one_eq_zero, MulZeroClass.zero_mul]
  | add a b ha hb iha ihb =>
    obtain ⟨qa, hqa, ea⟩ := iha
    obtain ⟨qb, hqb, eb⟩ := ihb
    refine ⟨qa + qb, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hqa hqb), ?_⟩
    rw [xpow_add_of_mem_lat hc hF ha hb, Derivation.leibniz, ea, eb, smul_eq_mul, smul_eq_mul]
    ring
  | neg a ha iha =>
    obtain ⟨qa, hqa, ea⟩ := iha
    refine ⟨-qa, by rwa [norm_neg], ?_⟩
    have hne : F.valuePow a ≠ 0 := hF.valuePow_ne_zero _ (mem_divisibleValueGroup_of_mem_lat hc hF ha)
    rw [xpow_neg hF (mem_divisibleValueGroup_of_mem_lat hc hF ha), Derivation.leibniz_inv, ea, smul_eq_mul]
    field_simp

theorem derivationsBasisAdjointValueGt_of_phi_eq (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) (s : ℝ)
    (hphi : derivationOrder D = (s : EReal)) (hlt : derivationOrder D < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a)) : DerivationsBasisAdjointValueGt D s := by
  classical
  haveI : CharZero k := hStd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF := hStd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h7, -, -, -, -, -, h10, -, -, -, h14,
    h15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hStd
  have hlt' : ((s : ℝ) : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun a => D a) := by rw [← hphi]; exact hlt
  obtain ⟨T, i₀, hi₀, τ, hT, -, -, hτ, hmain⟩ := DenseTowers.adaptedTowerExists K F hStd D hD s hphi hlt'
  obtain ⟨Dsh, hDsh⟩ := SplittingOperator.exists_approxDerivation_topField hStd hT hD (s + τ + 1)
  let Q : ℝ → RequirementRules T := fun _ =>
    { required := fun _ _ => ∅, latticeExponents := fun _ _ => ∅, maxIdealExponents := fun _ _ => ∅, residueConstants := fun _ _ => ∅ }
  have hQ : ∀ γ, (Q γ).IsAdmissible F := fun γ =>
    ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      by intro j d x hx; simp [Q] at hx, by intro j d e he; simp [Q] at he,
      by intro j d e he; simp [Q] at he, by intro j d x hx; simp [Q] at hx⟩
  have hQind : ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨R, γ, hRc, -, heta, hγG, hγLat, hsγ, -, V, hVLam, hV, -⟩ :=
    hmain Dsh hDsh 1 one_pos 1 one_pos Q hQ hQind

  obtain ⟨Dt, ⟨hDtDD, hDta⟩, -⟩ :=
    (h15.2.2.1 T hT).1 ((Algebra.linearMap (T.stageField F T.numBlocks) Ω).compDer Dsh)
  have hDta' : ∀ a : T.stageField F T.numBlocks, Dt a = (Dsh a : Ω) := fun a => by rw [hDta]; rfl

  set G := F.valuePow γ with hGdef
  have hG0 : G ≠ 0 := hF.valuePow_ne_zero _ hγG
  have hGn : ‖G‖ = Real.exp (-γ) := SplittingOperator.norm_xpow hF hγG
  have hDshV : ∀ a : T.stageField F T.numBlocks, (Dsh a : Ω) = G * (V a : Ω) := fun a => by
    rw [hV a, xpow_neg hF hγG, ← _root_.mul_assoc, mul_inv_cancel₀ hG0, _root_.one_mul]
  have hLJ : ∀ g ∈ R.stageRing T.numBlocks, g ∈ T.stageField F T.numBlocks ∧ ‖g‖ ≤ 1 := fun g hg => TowerChart.R_subset_normLeOneIn h7 hT.1 hRc le_rfl hg
  have hcoordR : ∀ f, R.coord f ∈ R.stageRing T.numBlocks := by
    rintro (i | j | p)
    · exact TowerChart.xp_mem_R R i T.numBlocks
    · exact R.kap_subset_R T.numBlocks (TowerChart.t_mem_kap hRc j)
    · exact TowerChart.u_mem_R R p p.1.isLt
  refine derivationsBasisAdjointValueGt_of_chart hStd h10 h15 hB hT hRc D hD s fun e f => ?_
  have hBspec := basisDerivationExtension_mem_boundedDerivations_and_extends h15 hT R e
  have hbLam : R.basisDerivation e ∈ R.logDerivations := (h10 T hT.1 R hRc).2.1 e
  have hBR : ∀ g ∈ R.stageRing T.numBlocks, basisDerivationExtension R e g ∈ R.stageRing T.numBlocks := fun g hg => by
    have hgL := (hLJ g hg).1
    have h1 := hBspec.2 ⟨g, hgL⟩
    change basisDerivationExtension R e g = _ at h1
    rw [h1]
    exact hbLam.1 ⟨g, hgL⟩ hg

  obtain ⟨q, hq, hBG⟩ : ∃ q : Ω, ‖q‖ ≤ 1 ∧ basisDerivationExtension R e G = q * G := by
    refine exists_logDerivative_monomial_of_mem_lattice hF hRc (basisDerivationExtension R e) (fun i => ?_) γ hγLat
    have h1 := basisDerivationExtension_coord h10 h15 hB hT R hRc e (.inl i)
    by_cases he : e = .inl i
    · subst he
      refine ⟨1, by simp, ?_⟩
      rw [_root_.one_mul]
      simpa [chartNormalizer, TowerChart.coord] using h1
    · refine ⟨0, by simp, ?_⟩
      rw [MulZeroClass.zero_mul]
      simpa [he, TowerChart.coord] using h1
  have hsplit : ⁅D, basisDerivationExtension R e⁆ = ⁅D - Dt, basisDerivationExtension R e⁆ + ⁅Dt, basisDerivationExtension R e⁆ := by
    rw [sub_lie, sub_add_cancel]
  rw [hsplit, chartCoefficient_add]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  ·
    have hDmD : D - Dt ∈ Curves.Local.Derivations.boundedDerivations k Ω := sub_mem hD hDtDD
    have hphi1 : ((s + τ + 1 : ℝ) : EReal) ≤ derivationOrder (D - Dt) := by
      rw [(h15.2.2.1 T hT).2 _ hDmD]
      have hf : (fun a : T.stageField F T.numBlocks => (D - Dt) a) = (fun h : T.stageField F T.numBlocks => D h - (Dsh h : Ω)) :=
        funext fun a => by rw [Derivation.sub_apply, hDta']
      rw [hf]
      exact hDsh
    have hph : ((s + τ : ℝ) : EReal) ≤ derivationOrder ⁅D - Dt, basisDerivationExtension R e⁆ := by
      calc ((s + τ : ℝ) : EReal) = ((s + τ + 1 : ℝ) : EReal) + ((-1 : ℝ) : EReal) := by
            rw [← EReal.coe_add]; ring_nf
        _ ≤ derivationOrder (D - Dt) + (-R.totalGap) := by
            refine add_le_add hphi1 ?_
            rw [EReal.coe_neg]
            exact EReal.neg_le_neg_iff.2 heta.le
        _ ≤ derivationOrder (D - Dt) + derivationOrder (basisDerivationExtension R e) := add_le_add le_rfl (neg_eta_le_phi_basisDerivationExtension h14 h15 hT hRc e)
        _ ≤ derivationOrder ⁅D - Dt, basisDerivationExtension R e⁆ := (h15.2.2.2.2.2.2.2.2 _ _ hDmD hBspec.1).2
    calc ‖chartCoefficient R ⁅D - Dt, basisDerivationExtension R e⁆ f‖ ≤ Real.exp (-(s + τ)) := chartCoefficient_norm_le hStd hRc _ hph f
      _ < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
  ·
    have hyL : R.coord f ∈ T.stageField F T.numBlocks := Curves.Local.Derivations.coord_mem_L_top hStd hT.1 hRc f
    set yL : T.stageField F T.numBlocks := ⟨R.coord f, hyL⟩ with hyLdef
    have hDty : Dt (R.coord f) = G * (V yL : Ω) := by
      rw [show R.coord f = (yL : Ω) from rfl, hDta', hDshV]
    have hByf : basisDerivationExtension R e (R.coord f) = if e = f then chartNormalizer R f else 0 := by
      rw [basisDerivationExtension_coord h10 h15 hB hT R hRc e f]
      split_ifs with h <;> simp [h]
    have hform : chartCoefficient R ⁅Dt, basisDerivationExtension R e⁆ f =
        (Dt (basisDerivationExtension R e (R.coord f)) - (G * basisDerivationExtension R e (V yL : Ω) + (V yL : Ω) * (q * G))) /
          chartNormalizer R f := by
      unfold chartCoefficient
      rw [Derivation.commutator_apply, hDty, Derivation.leibniz, hBG, smul_eq_mul, smul_eq_mul]
    have hkey : ∃ z ∈ R.stageRing T.numBlocks, chartCoefficient R ⁅Dt, basisDerivationExtension R e⁆ f = -(G * (basisDerivationExtension R e z + z * q)) := by
      rw [hform]
      rcases f with i | j | p
      · obtain ⟨g, hgR, hg⟩ := hVLam.2 i yL rfl
        refine ⟨g, hgR, ?_⟩
        have hx0 : R.monomial i ≠ 0 := TowerChart.xp_ne_zero R hF hRc.isBaseChart i
        have hBx : basisDerivationExtension R e (R.monomial i) = if e = .inl i then R.monomial i else 0 := by
          have := hByf
          simpa [chartNormalizer, TowerChart.coord] using this
        have hBV : basisDerivationExtension R e (V yL : Ω) = R.monomial i * basisDerivationExtension R e g + g * (if e = .inl i then R.monomial i else 0) := by
          rw [hg, Derivation.leibniz, hBx, smul_eq_mul, smul_eq_mul]
        have hDtB : Dt (basisDerivationExtension R e (R.coord (.inl i))) = if e = .inl i then G * (R.monomial i * g) else 0 := by
          rw [hByf]
          split_ifs with h
          · show Dt (R.coord (.inl i)) = _
            rw [hDty, hg]
          · simp
        rw [hDtB, hBV, hg]
        simp only [chartNormalizer, TowerChart.coord, Sum.isLeft_inl, if_true]
        split_ifs <;> field_simp <;> ring
      · have hw := hVLam.1 yL (hcoordR (.inr (.inl j)))
        refine ⟨(V yL : Ω), hw, ?_⟩
        have hDtB : Dt (basisDerivationExtension R e (R.coord (.inr (.inl j)))) = 0 := by
          rw [hByf]
          split_ifs <;> simp [chartNormalizer]
        rw [hDtB]
        simp only [chartNormalizer, Sum.isLeft_inr, Bool.false_eq_true, if_false, div_one]
        ring
      · have hw := hVLam.1 yL (hcoordR (.inr (.inr p)))
        refine ⟨(V yL : Ω), hw, ?_⟩
        have hDtB : Dt (basisDerivationExtension R e (R.coord (.inr (.inr p)))) = 0 := by
          rw [hByf]
          split_ifs <;> simp [chartNormalizer]
        rw [hDtB]
        simp only [chartNormalizer, Sum.isLeft_inr, Bool.false_eq_true, if_false, div_one]
        ring
    obtain ⟨z, hzR, hz⟩ := hkey
    rw [hz, norm_neg, norm_mul, hGn]
    have h1 : ‖basisDerivationExtension R e z + z * q‖ ≤ 1 := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hLJ _ (hBR z hzR)).2 ?_)
      rw [norm_mul]
      exact mul_le_one₀ (hLJ z hzR).2 (norm_nonneg _) hq
    calc Real.exp (-γ) * ‖basisDerivationExtension R e z + z * q‖ ≤ Real.exp (-γ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ < Real.exp (-s) := by rw [_root_.mul_one]; exact Real.exp_lt_exp.2 (by linarith)

theorem derivationsBasisAdjointValueGt_of_isAdmissibleLevel (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (s : ℝ) (hsee : Statement.IsAdmissibleLevel F D s) :
    DerivationsBasisAdjointValueGt D s := by
  obtain ⟨hD, hsG, hlev⟩ := hsee
  rcases hlev with hlt | ⟨heq, hlt⟩
  · exact derivationsBasisAdjointValueGt_of_lt_phi hStd D hD s hlt
  · exact derivationsBasisAdjointValueGt_of_phi_eq hStd D hD s heq.symm hlt

end Foliation.AllRanks.Local.Splitting

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations

universe v

variable {k Ω : Type v} [Field k] [NormedField Ω] [Algebra k Ω]

theorem adjointBasisValueGt (K : IntermediateField k Ω) (F : MonomialFrame K) : AdjointActionSmallBasis K F := by
  refine adjointBasisValueGt_of_derivationsBasisAdjointValueGt K F (latticeInterSubspace_basis Ω) (connMatrixValueGtOfLattice k Ω) ?_ ?_
  · intro hStd
    haveI : IsUltrametricDist Ω := hStd.1.2.1
    exact SplittingOperator.strictValuationGrowth K F hStd
  · intro hStd D s hsee
    haveI : IsUltrametricDist Ω := hStd.1.2.1
    exact derivationsBasisAdjointValueGt_of_isAdmissibleLevel hStd D s hsee

end Foliation.AllRanks.Local.Splitting
