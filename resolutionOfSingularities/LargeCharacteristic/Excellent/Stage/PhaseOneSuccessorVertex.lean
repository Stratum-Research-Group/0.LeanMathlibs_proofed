import LargeCharacteristic.Stage.PhaseOneGenBasis
import LargeCharacteristic.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Stage.LevelShear
import LargeCharacteristic.Stage.VertexFiltration
import LargeCharacteristic.Stage.LiftWeights
import LargeCharacteristic.Stage.Points
import LargeCharacteristic.Stage.PhaseOneSuccessorVertex
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneGenBasis
import LargeCharacteristic.Excellent.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist
import LargeCharacteristic.Excellent.Stage.PhaseOneEnd
import LargeCharacteristic.Excellent.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Excellent.Stage.LiftWeights
import LargeCharacteristic.Excellent.Stage.PhaseOneGenData
import LargeCharacteristic.Excellent.Stage.Points

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

open IsLocalRing

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

section Setting

variable [IsNoetherianRing R] [Fact (IsExcellentRing R)] (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt (st := st) I q hq)
    {N : ℕ} (hNe : Even N) (hN : 0 < N)
    (hconst : ∀ q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
      0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
        haveI := hq
        I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N))
    {e : Fin r → ℕ} (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st
      (fun i : ℤ => generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N)) e st')

include hS1 hS5 heft hle hNe hN hconst hst'

theorem successorVertex_comap_mem_sigma (hgood : IsLevelSuccessorGood st e st') (q' : Ideal st'.algebra)
    [q'.IsPrime] (hpt : st'.IsPoint q') (hT : st'.tauElem (Fin.last r) ∈ q') :
    q'.comap (levelShearBase st _ e st' hst'
        (filtrationGen_phaseOne I st io₀ ep₀ hS1 hS5 heft hle hNe hN hconst).2.1
        (filtrationGen_phaseOne I st io₀ ep₀ hS1 hS5 heft hle hNe hN hconst).1) ∈
      AffineStage.phaseOneSigma (st := st) I io₀ ep₀ := by
  obtain ⟨hFF, hFFtop, -⟩ := filtrationGen_phaseOne I st io₀ ep₀ hS1 hS5 heft hle hNe hN hconst
  set base := levelShearBase st _ e st' hst' hFFtop hFF with hbase
  have hqpt := levelShearBase_comap_isPoint st _ e st' hst' hFFtop hFF hgood q' hpt
  have : (q'.comap base).IsPrime := hqpt.1
  by_contra hqS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < 1 / N := by positivity
  have hle1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNr]; exact_mod_cast hN
  have hmap := (phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle (q'.comap base) hqpt
    hpos hle1).2 hqS
  have hnle : ¬ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (1 / N) ≤ q'.comap base := by
    intro hle'
    have h1 := Ideal.map_mono (f := algebraMap st.algebra (Localization.AtPrime (q'.comap base))) hle'
    rw [hmap, IsLocalization.AtPrime.map_eq_maximalIdeal] at h1
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h1)
  obtain ⟨h, hC, hq⟩ := Set.not_subset.1 hnle
  have hF1 : h ∈ (fun i : ℤ => generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N)) 1 := by
    have := filtrationGen_le_of_level (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) hpos hle1 hC
    simpa using this
  obtain ⟨y, hy⟩ := levelShearMap_exists_single st _ e st' hst' hFF 1 h hF1
  have hyT : y * st'.tauElem (Fin.last r) = base h := by
    apply levelShearMap_injective st _ e st' hst'
    rw [map_mul, hy, levelShearMap_tau_last st _ e st' hst' hFFtop, levelShearMap_levelShearBase,
      AddMonoidAlgebra.single_mul_single, mul_one]
    exact congrArg (fun k => AddMonoidAlgebra.single k h) (by funext _; simp)
  apply hq
  change base h ∈ q'
  rw [← hyT]
  exact Ideal.mul_mem_left _ _ hT

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem phaseOneSuccessorVertex_io_lt (hone : 1 < ioMu io₀)
    (hdim : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞))
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] (hpt : st'.IsPoint q')
    (hE : ExcLocal k d (Localization.AtPrime q')) (hT : st'.tauElem (Fin.last r) ∈ q') :
    io₀ < AffineStage.ioAt (st := st') I q' hq' := by
  classical
  obtain ⟨hFF, hFFtop, -⟩ := filtrationGen_phaseOne I st io₀ ep₀ hS1 hS5 heft hle hNe hN hconst
  set FF := fun i : ℤ => generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N) with hFFdef
  set base := levelShearBase st FF e st' hst' hFFtop hFF with hbase
  set q := q'.comap base with hqdef
  have hqpt : st.IsPoint q := levelShearBase_comap_isPoint st FF e st' hst' hFFtop hFF hgood q' hpt
  have hqS : q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ :=
    successorVertex_comap_mem_sigma I st io₀ ep₀ hS1 hS5 heft hle hNe hN hconst st' hst' hgood q' hpt hT
  have : q.IsPrime := hqpt.1
  have hEq := heft q hqpt
  have hqio : AffineStage.ioAt (st := st) I q hqS.1 = io₀ := hqS.2.2.1
  have hmu : 1 < I.mu (Localization.AtPrime q) := by
    rw [← hqio] at hone
    exact hone
  have hd := hdim q hqpt
  have := phaseOneSigma_isNoetherianRing st hS1
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  obtain ⟨m₀, e₀, f₀, x, Y, u, w, hl⟩ := I.lift _ hEq
  choose n hn using liftWeights_integral I (Localization.AtPrime q) x Y u w hl N hN hNe
    (hconst q hqS hqS.1)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlift' : IsInvariantLift (I.mu (Localization.AtPrime q)) (I.ideal (Localization.AtPrime q))
      (I.centre (Localization.AtPrime q)) x Y u (fun j => (n j : ℚ) / N) := by
    have hw : (fun j => (n j : ℚ) / N) = w := by
      funext j
      have h1 : ((n j : ℚ) : ℝ) = ((N * w j : ℚ) : ℝ) := by push_cast; exact hn j
      have h2 : (n j : ℚ) = N * w j := by exact_mod_cast h1
      rw [h2]
      field_simp
    rw [hw]
    exact hl

  set Φ : st'.algebra →+* Laurent (Localization.AtPrime q) 1 :=
    (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (algebraMap st.algebra (Localization.AtPrime q))).comp
      (levelShearMap st FF e st' hst') with hΦ
  have hΦc : ∀ y k, (Φ y).coeff k = algebraMap st.algebra (Localization.AtPrime q)
      ((levelShearMap st FF e st' hst' y).coeff k) := fun y k => by
    simp only [hΦ, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
  have hΦs : ∀ y k b, levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single k b →
      Φ y = AddMonoidAlgebra.single k (algebraMap st.algebra (Localization.AtPrime q) b) := by
    intro y k b h
    simp only [hΦ, RingHom.comp_apply, h, AddMonoidAlgebra.mapRingHom_single]
  have hCle : ∀ b, 0 < b → b ≤ 1 → AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ b ≤
      (vertexFiltrationM x Y N n (N * b)).comap (algebraMap st.algebra (Localization.AtPrime q)) := by
    intro b hb hb1 z hz
    have h1 := phaseOneGen_alg_mem_ideal I st io₀ ep₀ hS1 hS5 heft hle q hqS hb hb1 hz
    rw [hl.2.2.2.2.1 b hb hb1] at h1
    exact vertexFiltrationM_lift_le x Y N n (fun j => (w j : ℝ)) (fun j => hn j) hb1 h1
  have hFFM : ∀ (i : ℤ) (f : st.algebra), f ∈ FF i →
      algebraMap st.algebra (Localization.AtPrime q) f ∈ vertexFiltrationM x Y N n i := by
    intro i f hf
    have h1 := successorVertex_genFilt_le_comap (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀)
      (algebraMap st.algebra (Localization.AtPrime q)) (vertexFiltrationM x Y N n) (vertexFiltrationM_mul x Y N n)
      (fun t ht => vertexFiltrationM_eq_top x Y N n ht) (fun t t' h => vertexFiltrationM_antitone x Y N n h) N
      (Nat.cast_nonneg _) hCle (i / N) hf
    have h2 : (N : ℝ) * (i / N) = i := by field_simp
    rw [h2] at h1
    exact h1
  have hΦmem : ∀ y, Φ y ∈ vertexAlgebra x Y N n := by
    intro y
    rw [← AddMonoidAlgebra.sum_coeff_single (Φ y), Finsupp.sum]
    refine sum_mem fun k _ => ?_
    rw [hΦc]
    have h2 := hFFM _ _ (levelShearMap_coeff_mem_FF' st FF e st' hst' y k)
    have h3 := vertexFiltration_single_mem x Y N n (k := k 0)
      (g := algebraMap st.algebra (Localization.AtPrime q) ((levelShearMap st FF e st' hst' y).coeff k))
      (by simpa using h2)
    convert h3 using 2
    funext i
    rw [Subsingleton.elim i 0]
  set Φ' : st'.algebra →+* vertexAlgebra x Y N n := Φ.codRestrict _ hΦmem with hΦ'
  have hΦ'v : ∀ y, (Φ' y : Laurent (Localization.AtPrime q) 1) = Φ y := fun y => rfl

  let S : Submonoid st'.algebra :=
    { carrier := {y | ∃ t, t ∉ q ∧ levelShearMap st FF e st' hst' y = AddMonoidAlgebra.single 0 t}
      one_mem' := ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h),
        by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro a b ⟨t, ht, hta⟩ ⟨t', ht', htb⟩
        refine ⟨t * t', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht ht', ?_⟩
        rw [map_mul, hta, htb, AddMonoidAlgebra.single_mul_single, add_zero] }
  have hSbase : ∀ y ∈ S, ∃ t, t ∉ q ∧ y = base t := by
    rintro y ⟨t, ht, hy⟩
    refine ⟨t, ht, levelShearMap_injective st FF e st' hst' ?_⟩
    rw [hy, levelShearMap_levelShearBase]
  have hSdisj : Disjoint (S : Set st'.algebra) q' := by
    refine Set.disjoint_left.2 fun y hy hyq => ?_
    obtain ⟨t, ht, rfl⟩ := hSbase y hy
    exact ht hyq
  have hAlgO : ∀ c : Localization.AtPrime q,
      ((algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) :
        Laurent (Localization.AtPrime q) 1) = AddMonoidAlgebra.single 0 c := fun c => by
    change algebraMap (Localization.AtPrime q) (Laurent (Localization.AtPrime q) 1) c = _
    simp [AddMonoidAlgebra.coe_algebraMap]
  have hΦbase : ∀ b, Φ (base b) = AddMonoidAlgebra.single 0 (algebraMap st.algebra _ b) := fun b =>
    hΦs _ _ _ (levelShearMap_levelShearBase st FF e st' hst' hFFtop hFF b)
  have hbaseS : ∀ t, t ∉ q → base t ∈ S := fun t ht =>
    ⟨t, ht, levelShearMap_levelShearBase st FF e st' hst' hFFtop hFF t⟩

  have hfrac : ∀ (b : ℝ), 0 < b → b ≤ 1 → ∀ z ∈ I.ideal (Localization.AtPrime q) b,
      ∃ f ∈ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ b, ∃ t, t ∉ q ∧
        z * algebraMap st.algebra (Localization.AtPrime q) t = algebraMap st.algebra _ f := by
    intro b hb hb1 z hz
    rw [← (phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqpt hb hb1).1 hqS] at hz
    obtain ⟨⟨⟨f, hf⟩, ⟨t, ht⟩⟩, hft⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 hz
    exact ⟨f, hf, t, ht, hft⟩
  letI : Algebra st'.algebra (vertexAlgebra x Y N n) := Φ'.toAlgebra
  have hloc : IsLocalization S (vertexAlgebra x Y N n) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, t, ht, hy⟩
      have hu := IsLocalization.map_units (Localization.AtPrime q) (⟨t, ht⟩ : q.primeCompl)
      have heq : algebraMap st'.algebra (vertexAlgebra x Y N n) y =
          algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n) (algebraMap st.algebra _ t) := by
        apply Subtype.ext
        rw [hAlgO]
        exact hΦs y 0 t hy
      rw [heq]
      exact hu.map _
    · rintro ⟨z0, hz0⟩
      suffices H : ∃ (y : st'.algebra) (s : st'.algebra), s ∈ S ∧ z0 * Φ s = Φ y by
        obtain ⟨y, s, hs, h⟩ := H
        exact ⟨(y, ⟨s, hs⟩), Subtype.ext h⟩
      induction hz0 using Algebra.adjoin_induction with
      | mem g hg =>
        rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          refine ⟨st'.tauElem (Fin.last r), 1, S.one_mem, ?_⟩
          rw [map_one, mul_one, hΦs _ _ _ (levelShearMap_tau_last st FF e st' hst' hFFtop), map_one]
          exact vertexFiltration_T_eq x Y N n
        · have hx1 : x i ∈ I.ideal (Localization.AtPrime q) 1 := by
            rw [hl.2.2.2.2.1 1 one_pos le_rfl]
            exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
          obtain ⟨f, hf, t, ht, hft⟩ := hfrac 1 one_pos le_rfl _ hx1
          have hfF : f ∈ FF N := by
            have := filtrationGen_le_of_level (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) one_pos le_rfl hf
            simpa [hFFdef, div_self hNr.ne'] using this
          obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF N f hfF
          refine ⟨y, base t, hbaseS t ht, ?_⟩
          rw [hΦbase, hΦs _ _ _ hy]
          change AddMonoidAlgebra.single _ _ * _ = _
          rw [AddMonoidAlgebra.single_mul_single, add_zero, hft]
        · have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hl.1 j).1
          have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hl.1 j).2
          have hY1 : Y j ∈ I.ideal (Localization.AtPrime q) (w j) := by
            rw [hl.2.2.2.2.1 _ hw0 hw1]
            refine Submodule.mem_sup_right (Ideal.subset_span ⟨Finsupp.single j 1, ?_, ?_⟩)
            · rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
              simp
            · rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
              simp
          obtain ⟨f, hf, t, ht, hft⟩ := hfrac _ hw0 hw1 _ hY1
          have hfF : f ∈ FF (n j) := by
            have := filtrationGen_le_of_level (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) hw0 hw1 hf
            have hnw : ((n j : ℤ) : ℝ) / N = w j := by
              rw [Int.cast_natCast, hn j]; field_simp
            simp only [hFFdef, hnw]
            exact this
          obtain ⟨y, hy⟩ := levelShearMap_exists_single st FF e st' hst' hFF (n j) f hfF
          refine ⟨y, base t, hbaseS t ht, ?_⟩
          rw [hΦbase, hΦs _ _ _ hy]
          change AddMonoidAlgebra.single _ _ * _ = _
          rw [AddMonoidAlgebra.single_mul_single, add_zero, hft]
      | algebraMap c =>
        obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
        refine ⟨base b, base t, hbaseS t ht, ?_⟩
        rw [hΦbase, hΦbase]
        change algebraMap (Localization.AtPrime q) (Laurent (Localization.AtPrime q) 1) _ * _ = _
        rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AddMonoidAlgebra.single_mul_single, add_zero, IsLocalization.mk'_spec]
      | add a b _ _ ha hb =>
        obtain ⟨y1, s1, hs1, h1⟩ := ha
        obtain ⟨y2, s2, hs2, h2⟩ := hb
        refine ⟨y1 * s2 + y2 * s1, s1 * s2, S.mul_mem hs1 hs2, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
        ring
      | mul a b _ _ ha hb =>
        obtain ⟨y1, s1, hs1, h1⟩ := ha
        obtain ⟨y2, s2, hs2, h2⟩ := hb
        refine ⟨y1 * y2, s1 * s2, S.mul_mem hs1 hs2, ?_⟩
        rw [map_mul, map_mul, ← h1, ← h2]
        ring
    · intro y1 y2 h12
      have hd : Φ (y1 - y2) = 0 := by
        have := congrArg Subtype.val h12
        change Φ y1 = Φ y2 at this
        rw [map_sub, this, sub_self]
      set L := levelShearMap st FF e st' hst' (y1 - y2) with hL
      have hzero : ∀ kk, ∃ t : st.algebra, t ∉ q ∧ t * L.coeff kk = 0 := by
        intro kk
        have h0 : algebraMap st.algebra (Localization.AtPrime q) (L.coeff kk) = 0 := by
          rw [← hΦc, hd]; rfl
        obtain ⟨⟨t, ht⟩, htk⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h0
        exact ⟨t, ht, htk⟩
      choose tt htt1 htt2 using hzero
      set t := ∏ kk ∈ L.coeff.support, tt kk with ht
      have htq : t ∉ q := by
        intro hmem
        obtain ⟨kk, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
        exact htt1 kk hk
      refine ⟨⟨base t, hbaseS t htq⟩, ?_⟩
      rw [← sub_eq_zero, ← mul_sub]
      apply levelShearMap_injective st FF e st' hst'
      rw [map_mul, levelShearMap_levelShearBase, map_zero, ← hL]
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single L, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun kk hk => ?_
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      have : t * L.coeff kk = 0 := by
        rw [ht, ← Finset.prod_erase_mul _ _ hk, mul_assoc, htt2, mul_zero]
      rw [this, AddMonoidAlgebra.single_zero]

  set q₁ := q'.map (algebraMap st'.algebra (vertexAlgebra x Y N n)) with hq₁
  have hq₁p : q₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint S _ q' hq' hSdisj
  have hcomap : q₁.comap (algebraMap st'.algebra (vertexAlgebra x Y N n)) = q' :=
    IsLocalization.under_map_of_isPrime_disjoint S _ hq' hSdisj
  have halg : ∀ y, ((algebraMap st'.algebra (vertexAlgebra x Y N n) y : vertexAlgebra x Y N n) :
      Laurent (Localization.AtPrime q) 1) = Φ y := fun y => rfl
  have hT₁ : vertexT x Y N n ∈ q₁ := by
    have : vertexT x Y N n = algebraMap st'.algebra _ (st'.tauElem (Fin.last r)) := by
      apply Subtype.ext
      rw [halg, hΦs _ _ _ (levelShearMap_tau_last st FF e st' hst' hFFtop), map_one]
      exact vertexFiltration_T_eq x Y N n
    rw [this]
    exact Ideal.mem_map_of_mem _ hT
  have hm₁ : (maximalIdeal (Localization.AtPrime q)).map
      (algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n)) ≤ q₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have hb : b ∈ q := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ q b ⟨t, ht⟩).1 hz
    rw [Ideal.mem_comap]
    change algebraMap _ _ (IsLocalization.mk' (Localization.AtPrime q) b (⟨t, ht⟩ : q.primeCompl)) ∈ q₁
    rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    have : algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n) (algebraMap st.algebra _ b) =
        algebraMap st'.algebra _ (base b) := Subtype.ext (by rw [hAlgO, halg, hΦbase])
    rw [this]
    exact Ideal.mem_map_of_mem _ hb

  have hkey : ∀ (hX : ∀ i, vertexX x Y N n i ∈ q₁) (hY : ∀ j, vertexY x Y N n j ∈ q₁) (i0 : ℤ),
      1 ≤ i0 → ∀ g0 (hg0 : g0 ∈ vertexFiltrationM x Y N n i0),
        (⟨AddMonoidAlgebra.single (fun _ => -i0) g0,
          vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using hg0)⟩ : vertexAlgebra x Y N n) ∈ q₁ := by
    intro hX hY i0 hi0 g0 hg0
    induction hg0 using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨α, β, hw, rfl⟩ := hg
      have hw' : (0 : ℤ) ≤ -i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ) := by
        have : ((0 : ℤ) : ℝ) ≤ ((-i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      have hm := Int.toNat_of_nonneg hw'
      have heq : (⟨AddMonoidAlgebra.single (fun _ => -i0) ((∏ i, x i ^ α i) * ∏ j, Y j ^ β j),
          vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show (∏ i, x i ^ α i) * ∏ j, Y j ^ β j ∈ vertexFiltrationM x Y N n i0 from
            Ideal.subset_span ⟨α, β, hw, rfl⟩))⟩ : vertexAlgebra x Y N n) =
          (∏ i, vertexX x Y N n i ^ α i) * (∏ j, vertexY x Y N n j ^ β j) *
            vertexT x Y N n ^ (-i0 + N * ∑ i, (α i : ℤ) + ∑ j, (β j : ℤ) * (n j : ℤ)).toNat := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
        rw [vertexFiltration_monomial_eq x Y N n (-i0) α β _ hm, vertexFiltration_T_eq x Y N n]
        rfl
      rw [heq]
      by_cases hα : α = 0
      · by_cases hβ : β = 0
        · exfalso
          subst hα hβ
          simp at hw
          have : (1 : ℝ) ≤ i0 := by exact_mod_cast hi0
          linarith
        · obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
            by_contra hc; push Not at hc; exact hβ (Finsupp.ext hc)
          refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hY j) _ (Nat.pos_of_ne_zero hj))
      · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
          by_contra hc; push Not at hc; exact hα (Finsupp.ext hc)
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hX i) _ (Nat.pos_of_ne_zero hi))
    | zero =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (0 : Localization.AtPrime q),
          vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (zero_mem (vertexFiltrationM x Y N n i0)))⟩ :
            vertexAlgebra x Y N n) = 0 := Subtype.ext (by simp)
      rw [this]
      exact zero_mem _
    | add a b ha hb iha ihb =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (a + b),
          vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show a + b ∈ vertexFiltrationM x Y N n i0 from add_mem ha hb))⟩ :
            vertexAlgebra x Y N n) =
          ⟨_, vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show a ∈ vertexFiltrationM x Y N n i0 from ha))⟩ +
            ⟨_, vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show b ∈ vertexFiltrationM x Y N n i0 from hb))⟩ :=
        Subtype.ext (by simp [AddMonoidAlgebra.single_add])
      rw [this]
      exact add_mem iha ihb
    | smul c a ha iha =>
      have : (⟨AddMonoidAlgebra.single (fun _ => -i0) (c • a),
          vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show c • a ∈ vertexFiltrationM x Y N n i0 from Submodule.smul_mem _ c ha))⟩ :
            vertexAlgebra x Y N n) =
          algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n) c *
            ⟨_, vertexFiltration_single_mem x Y N n (k := -i0) (by simpa using (show a ∈ vertexFiltrationM x Y N n i0 from ha))⟩ := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, hAlgO]
        show AddMonoidAlgebra.single (fun _ => -i0) (c • a) =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun _ => -i0) a
        rw [AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ iha
  have hnot : ¬ ((∀ i, vertexX x Y N n i ∈ q₁) ∧ ∀ j, vertexY x Y N n j ∈ q₁) := by
    rintro ⟨hX, hY⟩
    obtain ⟨-, l, c, g, hg, hc, hgq⟩ := (hgood q' hq').1 hpt.2.2
    have hgm := eq_monomial_of_isHomogeneousOfDegree hg
    obtain ⟨h, hF⟩ := (hst' l c ((g : Laurent R (r + 1)).coeff (Fin.snoc l c))).1 (g.2 _)
    have hgeq : g = ⟨_, levelShearMap_monomial_mem st FF e st' hst' h hF⟩ := Subtype.ext hgm
    have hgl := levelShearMap_monomial st FF e st' hst' h hF
    rw [← hgeq] at hgl
    have hi1 : 1 ≤ ∑ j, (e j : ℤ) * l j - c := by omega
    have hM := hFFM _ _ hF
    have h1 := hkey hX hY _ hi1 _ hM
    have hΦg : algebraMap st'.algebra (vertexAlgebra x Y N n) g = ⟨_, vertexFiltration_single_mem x Y N n
        (k := -(∑ j, (e j : ℤ) * l j - c)) (by simpa using hM)⟩ := by
      apply Subtype.ext
      rw [halg, hΦs _ _ _ hgl]
      congr 1
      funext _
      ring
    apply hgq
    rw [← hcomap, Ideal.mem_comap, hΦg]
    exact h1

  have hq₁hom : IsHomogeneousIdealOf q₁ := by
    intro z hz kk hk
    obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, hzs⟩ := (IsLocalization.mem_map_algebraMap_iff S _).1 hz
    obtain ⟨t, ht, rfl⟩ := hSbase s hs
    have hzs' : (z : Laurent (Localization.AtPrime q) 1) *
        AddMonoidAlgebra.single 0 (algebraMap st.algebra _ t) = Φ y := by
      have := congrArg Subtype.val hzs
      simp only [Subalgebra.coe_mul] at this
      rw [halg, halg, hΦbase] at this
      exact this
    have hcoef : (z : Laurent (Localization.AtPrime q) 1).coeff kk *
        algebraMap st.algebra (Localization.AtPrime q) t = (Φ y).coeff kk := by
      rw [← hzs', AddMonoidAlgebra.coeff_mul_single_zero]
    obtain ⟨yk, hyk1, hyk2⟩ := levelShearMap_exists_part st FF e st' hst' y kk
    have hykq : yk ∈ q' := hyk2 q' hpt.2.1 hy
    have hu := IsLocalization.map_units (Localization.AtPrime q) (⟨t, ht⟩ : q.primeCompl)
    obtain ⟨v, hv⟩ := hu
    have heq : (⟨Laurent.component (z : Laurent (Localization.AtPrime q) 1) kk, hk⟩ :
        vertexAlgebra x Y N n) = algebraMap st'.algebra _ yk *
          algebraMap (Localization.AtPrime q) (vertexAlgebra x Y N n) (↑v⁻¹) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, hAlgO, halg, hΦs _ _ _ hyk1, ← hΦc, ← hcoef,
        AddMonoidAlgebra.single_mul_single, add_zero]
      change Laurent.monomial kk _ = _
      simp only [Laurent.monomial]
      congr 1
      change (z : Laurent (Localization.AtPrime q) 1).coeff kk = _
      rw [← hv, mul_assoc, Units.mul_inv, mul_one]
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hykq)

  have : q₁.IsPrime := hq₁p
  have hl1 : IsLocalization.AtPrime (Localization.AtPrime q₁)
      (q₁.comap (algebraMap st'.algebra (vertexAlgebra x Y N n))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization S _ q₁
  have hkey2 : ∀ (P P' : Ideal st'.algebra) [P.IsPrime] [P'.IsPrime], P = P' →
      IsLocalization.AtPrime (Localization.AtPrime q₁) P →
        IsLocalization.AtPrime (Localization.AtPrime q₁) P' := by
    intro P P' _ _ h
    subst h
    exact id
  have hl2 := hkey2 _ q' hcomap hl1
  let e0 : Localization.AtPrime q' ≃ₐ[st'.algebra] Localization.AtPrime q₁ :=
    IsLocalization.algEquiv q'.primeCompl _ _
  have hbaseR : ∀ a : R, levelShearMap st FF e st' hst' (algebraMap R st'.algebra a) =
      AddMonoidAlgebra.single 0 (algebraMap R st.algebra a) := by
    intro a
    have h0 : Laurent.monomial (0 : Fin r → ℤ) a ∈ st.algebra := by
      have := (st.algebra).algebraMap_mem a
      simpa [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap] using this
    have hF : (⟨_, h0⟩ : st.algebra) ∈ FF (∑ j, (e j : ℤ) * (0 : Fin r → ℤ) j - 0) := by
      have htop : FF (∑ j, (e j : ℤ) * (0 : Fin r → ℤ) j - 0) = ⊤ := hFFtop _ (by simp)
      rw [htop]; trivial
    have heq : algebraMap R st'.algebra a = ⟨_, levelShearMap_monomial_mem st FF e st' hst' h0 hF⟩ := by
      apply Subtype.ext
      change algebraMap R (Laurent R (r + 1)) a = Laurent.monomial (Fin.snoc 0 0) a
      rw [AddMonoidAlgebra.coe_algebraMap]
      simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, Laurent.monomial]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [heq, levelShearMap_monomial st FF e st' hst' h0 hF]
    congr 1
    funext _; simp
  have hk : ∀ c : k, e0 (algebraMap k (Localization.AtPrime q') c) =
      algebraMap k (Localization.AtPrime q₁) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k st'.algebra (Localization.AtPrime q') c, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply k (vertexAlgebra x Y N n) (Localization.AtPrime q₁) c,
      IsScalarTower.algebraMap_apply st'.algebra (vertexAlgebra x Y N n) (Localization.AtPrime q₁)]
    congr 1
    apply Subtype.ext
    rw [halg, IsScalarTower.algebraMap_apply k R st'.algebra c, hΦs _ _ _ (hbaseR _)]
    change _ = algebraMap k (Laurent (Localization.AtPrime q) 1) c
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      IsScalarTower.algebraMap_apply k st.algebra (Localization.AtPrime q) c,
      IsScalarTower.algebraMap_apply k R st.algebra c]
  let e' : Localization.AtPrime q' ≃ₐ[k] Localization.AtPrime q₁ :=
    AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) hk
  obtain ⟨hmuE, hinvE, -, -⟩ := I.map_algEquiv _ _ e' hE
  have hv := I.vertex (Localization.AtPrime q) hEq hd hmu m₀ e₀ f₀ x Y u N n hN hlift' q₁ hq₁hom hT₁
    hm₁ hnot
  rw [hmuE, hinvE] at hv
  rw [← hqio]
  exact hv

end Setting

end LargeCharacteristic.Excellent

end
