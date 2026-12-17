import LargeCharacteristic.Stage.PhaseOneA
import LargeCharacteristic.Stage.PhaseOneB
import LargeCharacteristic.Stage.GeneralStepScheme
import LargeCharacteristic.Stage.Hypotheses
import LargeCharacteristic.Stage.PhaseOneFiltration
import LargeCharacteristic.Stage.FiltrationLocalisation
import LargeCharacteristic.Stage.Localisation
import LargeCharacteristic.Stage.FirstStep
import LargeCharacteristic.Stage.PointRings
import LargeCharacteristic.Stage.PhaseOneFinite
import LargeCharacteristic.Stage.NextPoint
import LargeCharacteristic.Stage.CentreIdealLocalisation

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData} {p : ℕ}

theorem phaseOne_exists_stepData (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) :
    ∃ (N : ℕ) (e : Fin st.r → ℕ), ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e := by
  classical
  obtain ⟨U0, q0, hq0, hpt0, hio0, hep0⟩ := hep₀
  set D := I.den (ofLex io₀).2 with hDdef
  have hDpos : 0 < D := I.den_pos _
  have hDinv : ∀ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
      st.pointIo I f U q hq = io₀ →
      (letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
       haveI := hq
       I.den (I.inv (Localization.AtPrime q)) = D) := by
    intro U q hq hio
    rw [hDdef, ← hio]
    rfl
  have hm : ∀ j, ∃ m : ℕ, m ≤ D ∧ ep₀ j = m / D := by
    intro j
    let _ : Algebra k Γ(X, U0) := (baseRingHom f U0).toAlgebra
    have _ := hq0
    obtain ⟨hN0, -⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U0
    have hE0 := (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U0 q0 hpt0).1
    obtain ⟨m, hmle, hmeq⟩ := phaseOne_epAt_den I (st.affine U0) (hst U0).1 (hst U0).2.2.2.2.1
      q0 hpt0 hE0 j
    have hd := hDinv U0 q0 hq0 hio0
    rw [hd] at hmle hmeq
    refine ⟨m, hmle, ?_⟩
    rw [← hep0]
    exact hmeq
  choose m hmle hmeq using hm
  refine ⟨2 * D, fun j => 2 * m j, fun U => ?_⟩
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  obtain ⟨hN, -⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  have hfin : Algebra.FiniteType k Γ(X, U) := finiteType_affineOpen f hX.2.2.1 U
  obtain ⟨h1, h2, h3, -, h5, -, -⟩ := hst U
  refine ⟨⟨hN, hfin, h1, h2, h3, h5, fun q _ hq =>
      (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q hq).1,
    fun q _ hq => (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q hq).2,
    fun q hq hpt => hio₀.2 ⟨U, q, hq, hpt, rfl⟩, hmu⟩, ?_⟩
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  refine ⟨⟨D, two_mul D⟩, by omega, fun j => ?_, fun j => ⟨m j, two_mul (m j)⟩, ?_⟩
  · rw [hmeq j]
    push_cast
    field_simp
  · rintro q ⟨hqp, hpt, hio, -⟩ hq i a hi0 hiN ha ha'
    have _ := hq
    have hE := (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q hpt).1
    have hd : I.den (I.inv (Localization.AtPrime q)) = D := hDinv U q hq hio
    have hi : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi0
    have e1 : (2 * (i : ℝ)) / ((2 * D : ℕ) : ℝ) = (i.toNat : ℝ) / D := by
      rw [hi]; push_cast; field_simp
    have e2 : (2 * (i : ℝ) + 2) / ((2 * D : ℕ) : ℝ) = ((i.toNat : ℝ) + 1) / D := by
      rw [hi]; push_cast; field_simp
    rw [e1] at ha
    rw [e2] at ha' ⊢
    have hle : ((i.toNat : ℝ) + 1) / D ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hDpos)]
      have : (2 * i + 2 : ℤ) ≤ (2 * D : ℕ) := hiN
      have h' : (i : ℝ) + 1 ≤ D := by
        have : (2 * (i : ℝ) + 2) ≤ 2 * (D : ℝ) := by exact_mod_cast this
        linarith
      linarith
    rw [← hd] at ha ha' hle ⊢
    exact I.ideal_eq_of_den (Localization.AtPrime q) hE i.toNat a ha ha' hle

theorem phaseOne_centreIdeal_map_basicOpen (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (io₀ : Lex (ℕᵒᵈ × ENNReal)) (ep₀ : Fin st.r → ℝ)
    (hset : ∀ V : X.affineOpens,
      letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
      PhaseOneSetting I (st.affine V) io₀)
    (U : X.affineOpens) (g : Γ(X, U))
    (φ : (st.affine U).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine U).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, U) st.r).coeff l))
    (hloc : letI := φ.toAlgebra
      IsLocalization.Away (algebraMap Γ(X, U) (st.affine U).algebra g)
        (st.affine (X.affineBasicOpen g)).algebra)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    letI : Algebra k Γ(X, X.affineBasicOpen g) := (baseRingHom f (X.affineBasicOpen g)).toAlgebra
    (st.affine (X.affineBasicOpen g)).phaseOneCentreIdeal I io₀ ep₀ a =
      ((st.affine U).phaseOneCentreIdeal I io₀ ep₀ a).map φ := by
  exact centreIdealLocalisation_basicOpen I f st io₀ ep₀ hset U g φ hφ hloc a ha ha'

theorem phaseOne_exists_filtration (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) (N : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e) :
    ∃ F : st.Filtration, F.nu = 1 ∧ F.N = N ∧ F.eps = e ∧ ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      (F.D U).FF = phaseOneFiltration I (st.affine U) io₀ ep₀ N := by
  classical
  refine ⟨{ D := fun U => by
              letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
              exact phaseOneStageFiltration I (st.affine U) io₀ ep₀ (hD U).1 (hD U).2
            N := N
            nu := 1
            eps := e
            one_le_nu := le_rfl
            N_eq := fun _ => rfl
            nu_eq := fun _ => rfl
            eps_eq := fun _ => rfl
            map_plusIdeal := ?_ }, rfl, rfl, rfl, fun _ => rfl⟩
  intro U g v
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U g
  refine (AffineStage.StageFiltration.plusIdeal_map_of_isLocalization _ _ _ g
    (U.2.isLocalization_basicOpen g) φ hφ (fun l => ((st.J l).map_ideal_basicOpen U g).symm)
    (fun i => ?_) v).symm
  show generatedFiltration _ _ = (generatedFiltration _ _).map φ
  rw [generatedFiltration_map]
  exact generatedFiltration_congr (fun b hb hb' =>
    phaseOne_centreIdeal_map_basicOpen (p := p) f I hX st hst io₀ ep₀ (fun V => (hD V).1) U g φ hφ
      hloc b hb hb') _

theorem phaseOne_next_isPhaseOne (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) (N : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFN : F.N = N) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      (F.D U).FF = phaseOneFiltration I (st.affine U) io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    (st.next F M j hM).IsPhaseOne U₀ II := by
  classical
  intro U
  have hl := hlink U
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := hst U
  obtain ⟨hset, hdat⟩ := hD U
  rw [Stage.affine_next]
  have hnu : (F.D U).nu = 1 := (F.nu_eq U).trans hF1
  have he : (F.D U).eps = e := (F.eps_eq U).trans hFe
  refine ⟨(F.D U).next_S1 h1 M j hM, (F.D U).next_S2 hM hl, (F.D U).next_S3 h3 hM hl,
    (F.D U).next_S4 _ ?_ h4 ?_ M j hM, ?_, (F.D U).next_S7 _ h7 hM hl,
    (F.D U).next_S8 _ h8 hM hl⟩
  · rintro x ⟨y, -, rfl⟩
    exact (U.2.primeIdealOf y).isPrime
  · intro x hx i
    rw [hFF U]
    exact phaseOne_filtration_trivial I (st.affine U) io₀ ep₀ hset hdat _ h4 (h.primesIn_le U)
      (h.primesIn_regular U) x hx i
  · exact phaseOne_successor_S5 I (st.affine U) io₀ ep₀ hset hdat _
      (phaseOne_isLevelSuccessor_next I (st.affine U) io₀ ep₀ (F.D U) (hFF U) hnu he M j hM)
      (phaseOne_isLevelSuccessorGood_next (st.affine U) (F.D U) hnu he hM hl)

theorem phaseOne_next_ioSet_nonempty (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) (N : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFN : F.N = N) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      (F.D U).FF = phaseOneFiltration I (st.affine U) io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) (hne : (st.ioSet I f).Nonempty) :
    ((st.next F M j hM).ioSet I f).Nonempty := by
  classical
  obtain ⟨-, U, q, hq, hpt, -⟩ := hne
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  obtain ⟨q₀, hq₀, -, -, hreg, -⟩ :=
    (st.affine U).exists_minimal_point (hst U).1 (hst U).2.1 (hst U).2.2.1 q hpt
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  obtain ⟨hset, hdat⟩ := hD U
  have hq₀p := hq₀.1
  have hnot : q₀ ∉ (st.affine U).phaseOneSigma I io₀ ep₀ := by
    rintro ⟨hqp, -, hio, -⟩
    have hE := (eftLocal_of_isPoint (p := p) f hX st (Or.inl hst) U q₀ hq₀).1
    have hmu1 : I.mu (Localization.AtPrime q₀) = 1 := (I.reg _ hE).2 (hreg hqp)
    have h1 : ioMu io₀ = 1 := by
      rw [← hio]
      exact hmu1
    omega
  have hFF1 : ¬ (F.D U).FF 1 ≤ q₀ := by
    rw [hFF U]
    intro hle
    have hC : (st.affine U).phaseOneCentreIdeal I io₀ ep₀ 1 ≤
        phaseOneFiltration I (st.affine U) io₀ ep₀ N 1 := by
      intro x hx
      unfold phaseOneFiltration generatedFiltration
      have hlev : (∀ _i : Fin 1, 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
          (((1 : ℤ) : ℝ) / N) ≤ ∑ _i : Fin 1, (1 : ℝ) := by
        refine ⟨fun _ => ⟨one_pos, le_rfl⟩, ?_⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Int.cast_one]
        exact div_le_one_of_le₀ (by exact_mod_cast hdat.pos_N) (Nat.cast_nonneg _)
      have hone : x ∈ ∏ _i : Fin 1, (st.affine U).phaseOneCentreIdeal I io₀ ep₀ 1 := by
        simpa using hx
      exact Ideal.mem_iSup_of_mem 1 (Ideal.mem_iSup_of_mem (fun _ => (1 : ℝ))
        (Ideal.mem_iSup_of_mem hlev hone))
    have hmap := (phaseOne_map_centreIdeal I (st.affine U) io₀ ep₀ hset q₀ hq₀ one_pos le_rfl).2 hnot
    have hle' : ((st.affine U).phaseOneCentreIdeal I io₀ ep₀ 1).map
        (algebraMap (st.affine U).algebra (Localization.AtPrime q₀)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime q₀) := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime q₀) q₀ x).2 (hle (hC hx))
    rw [hmap] at hle'
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle')
  obtain ⟨q', hq'⟩ := (F.D U).exists_next_point hM (hlink U) q₀ hq₀ hFF1
  have hA := st.affine_next F M j hM U
  have hex : ∃ q'' : Ideal ((st.next F M j hM).affine U).algebra,
      ((st.next F M j hM).affine U).IsPoint q'' := by
    rw [hA]
    exact ⟨q', hq'⟩
  obtain ⟨q'', hq''⟩ := hex
  exact ⟨_, U, q'', hq''.1, hq'', rfl⟩

theorem phaseOne_next_point (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) (N : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFN : F.N = N) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      (F.D U).FF = phaseOneFiltration I (st.affine U) io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) (U : X.affineOpens)
    (q' : Ideal ((st.next F M j hM).affine U).algebra) (hq : q'.IsPrime)
    (hpt : ((st.next F M j hM).affine U).IsPoint q') :
    io₀ < (st.next F M j hM).pointIo I f U q' hq ∨
      ∃ (q : Ideal (st.affine U).algebra) (hq₁ : q.IsPrime), (st.affine U).IsPoint q ∧
        st.pointIo I f U q hq₁ = (st.next F M j hM).pointIo I f U q' hq ∧
        (st.next F M j hM).pointEp I f U q' hq = Fin.snoc (st.pointEp I f U q hq₁) 0 ∧
        (st.pointIo I f U q hq₁ = io₀ → st.pointEp I f U q hq₁ ≠ ep₀) := by
  classical
  have hst' := phaseOne_next_isPhaseOne (p := p) f I hX h st hst io₀ hio₀ hmu ep₀ hep₀ N e hD F
    hF1 hFN hFe hFF M j hM hj hlink
  have hE' := (eftLocal_of_isPoint (p := p) f hX _ (Or.inl hst') U q' hpt).1
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  obtain ⟨hset, hdat⟩ := hD U
  have hl := hlink U
  have hnu : (F.D U).nu = 1 := (F.nu_eq U).trans hF1
  have he : (F.D U).eps = e := (F.eps_eq U).trans hFe
  have hsucc := phaseOne_isLevelSuccessor_next I (st.affine U) io₀ ep₀ (F.D U) (hFF U) hnu he M j hM
  have hgood := phaseOne_isLevelSuccessorGood_next (st.affine U) (F.D U) hnu he hM hl
  simp only [Stage.pointIo] at hE' ⊢
  delta Stage.pointEp
  have hA := st.affine_next F M j hM U
  generalize (st.next F M j hM).affine U = A at q' hq hpt hA hE' ⊢
  subst hA
  by_cases hT : ((F.D U).next M j hM).tauElem (Fin.last st.r) ∈ q'
  · left
    exact @phaseOne_successor_io_lt k _ d I _ _ _ st.r (st.affine U) io₀ ep₀ hset N e hdat _ hsucc
      hgood q' hq hpt hE' hT
  · right
    obtain ⟨q, hq₁, hqpt, hnotSigma, hio, hep⟩ := @phaseOne_successor_of_T_notMem k _ d I _ _ _ st.r
      (st.affine U) io₀ ep₀ hset N e hdat _ hsucc hgood q' hq hpt hT
    exact ⟨q, hq₁, hqpt, hio.symm, hep, fun hio₀' hep₀' => hnotSigma ⟨hq₁, hqpt, hio₀', hep₀'⟩⟩

theorem phaseOne_next_progress (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (io₀ : Lex (ℕᵒᵈ × ENNReal)) (hio₀ : IsLeast (st.ioSet I f) io₀)
    (hmu : 1 < ioMu io₀) (ep₀ : Fin st.r → ℝ) (hep₀ : ep₀ ∈ st.epSet I f io₀) (N : ℕ)
    (e : Fin st.r → ℕ)
    (hD : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      PhaseOneSetting I (st.affine U) io₀ ∧ PhaseOneStepData I (st.affine U) io₀ ep₀ N e)
    (F : st.Filtration) (hF1 : F.nu = 1) (hFN : F.N = N) (hFe : F.eps = e)
    (hFF : ∀ U : X.affineOpens,
      letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
      (F.D U).FF = phaseOneFiltration I (st.affine U) io₀ ep₀ N)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    PhaseOneProgress I f (st.next F M j hM) st := by
  classical
  have hst' := phaseOne_next_isPhaseOne (p := p) f I hX h st hst io₀ hio₀ hmu ep₀ hep₀ N e hD F
    hF1 hFN hFe hFF M j hM hj hlink
  obtain ⟨-, hepfin⟩ := ioSet_finite (p := p) f I hX h st hst
  obtain ⟨hfin', -⟩ := ioSet_finite (p := p) f I hX h _ hst'
  have hne' := phaseOne_next_ioSet_nonempty (p := p) f I hX h st hst io₀ hio₀ hmu ep₀ hep₀ N e hD
    F hF1 hFN hFe hFF M j hM hj hlink ⟨io₀, hio₀.1⟩
  have hne'' : hfin'.toFinset.Nonempty := ⟨_, hfin'.mem_toFinset.2 hne'.some_mem⟩
  have hv' : IsLeast ((st.next F M j hM).ioSet I f) (hfin'.toFinset.min' hne'') :=
    ⟨hfin'.mem_toFinset.1 (Finset.min'_mem _ _),
      fun x hx => Finset.min'_le _ _ (hfin'.mem_toFinset.2 hx)⟩
  refine ⟨io₀, _, hio₀, hv', ?_⟩
  set v' := hfin'.toFinset.min' hne''
  have hkey := phaseOne_next_point (p := p) f I hX h st hst io₀ hio₀ hmu ep₀ hep₀ N e hD F hF1
    hFN hFe hFF M j hM hj hlink
  obtain ⟨U, q', hq, hpt, hv'eq⟩ := hv'.1
  rcases hkey U q' hq hpt with hlt | ⟨q, hq₁, hqpt, hio, -, -⟩
  · left
    rw [← hv'eq]
    exact hlt
  · have hge : io₀ ≤ v' := by
      rw [← hv'eq, ← hio]
      exact hio₀.2 ⟨U, q, hq₁, hqpt, rfl⟩
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hsub : (st.next F M j hM).epSet I f v' ⊆
          (fun e : Fin st.r → ℝ => (Fin.snoc (α := fun _ => ℝ) e 0 : Fin (st.r + 1) → ℝ)) ''
            (st.epSet I f io₀ \ {ep₀}) := by
        rintro e' ⟨U', q'', hq'', hpt'', hio'', rfl⟩
        rcases hkey U' q'' hq'' hpt'' with hlt₂ | ⟨q₂, hq₂, hqpt₂, hio₂, hep₂, hne₂⟩
        · exfalso
          rw [hio'', ← heq] at hlt₂
          exact lt_irrefl _ hlt₂
        · have hio₂' : st.pointIo I f U' q₂ hq₂ = io₀ := by rw [hio₂, hio'', ← heq]
          refine ⟨st.pointEp I f U' q₂ hq₂, ⟨⟨U', q₂, hq₂, hqpt₂, hio₂', rfl⟩, ?_⟩, hep₂.symm⟩
          intro hmem
          rw [Set.mem_singleton_iff] at hmem
          exact hne₂ hio₂' hmem
      have hfinE := hepfin io₀
      have hfinD : (st.epSet I f io₀ \ {ep₀}).Finite := hfinE.subset Set.diff_subset
      calc ((st.next F M j hM).epSet I f v').ncard
          ≤ ((fun e : Fin st.r → ℝ => (Fin.snoc (α := fun _ => ℝ) e 0 : Fin (st.r + 1) → ℝ)) ''
              (st.epSet I f io₀ \ {ep₀})).ncard := Set.ncard_le_ncard hsub (hfinD.image _)
        _ ≤ (st.epSet I f io₀ \ {ep₀}).ncard := Set.ncard_image_le hfinD
        _ < (st.epSet I f io₀).ncard := Set.ncard_diff_singleton_lt_of_mem hep₀ hfinE

end LargeCharacteristic

end
