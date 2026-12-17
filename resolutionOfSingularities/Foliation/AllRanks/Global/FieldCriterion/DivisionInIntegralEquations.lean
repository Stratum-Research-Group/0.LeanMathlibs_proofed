import Foliation.AllRanks.Global.FieldCriterion.RootStepFromLocalEquation
import Foliation.AllRanks.Global.FieldCriterion.PrimeSetsOfSubalgebras
import Foliation.AllRanks.Global.FieldCriterion.RootChartBookkeepingGeneric
import Foliation.AllRanks.Global.Stages.LiesOverLocal
import Foliation.AllRanks.Global.Stages.BasicOpenPieces
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def divMemSubmodule (B L : Subalgebra k E) (hBL : B ≤ L) (c : E) : Submodule B E where
  carrier := {z | z / c ∈ L}
  add_mem' := by
    intro a b ha hb
    show (a + b) / c ∈ L
    rw [add_div]; exact L.add_mem ha hb
  zero_mem' := by
    show (0 : E) / c ∈ L
    rw [zero_div]; exact L.zero_mem
  smul_mem' := by
    intro r z hz
    show (r • z) / c ∈ L
    rw [Algebra.smul_def, mul_div_assoc]
    exact L.mul_mem (hBL r.2) hz

theorem mem_divMemSubmodule {B L : Subalgebra k E} {hBL : B ≤ L} {c z : E} : z ∈ divMemSubmodule B L hBL c ↔ z / c ∈ L := Iff.rfl

theorem pow_le_divMemSubmodule {B L : Subalgebra k E} (hBL : B ≤ L) {c : E} (hc : c ≠ 0) (M : Submodule B E)
    (hM : M ≤ divMemSubmodule B L hBL c) : ∀ m : ℕ, M ^ m ≤ divMemSubmodule B L hBL (c ^ m) := by
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hz
    show algebraMap B E b / c ^ 0 ∈ L
    rw [pow_zero, div_one]; exact hBL b.2
  | succ m ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 (fun a ha b hb => ?_)
    have h1 : a / c ^ m ∈ L := ih ha
    have h2 : b / c ∈ L := hM hb
    show a * b / c ^ (m + 1) ∈ L
    have e : a * b / c ^ (m + 1) = (a / c ^ m) * (b / c) := by
      rw [pow_succ]; field_simp
    rw [e]; exact L.mul_mem h1 h2

theorem div_mem_of_integral_equation {L : Subalgebra k E} (hL : Stages.IsIntClosedInFracE L) {w c0 : E} (hw : w ∈ L) (hc0L : c0 ∈ L)
    (hc0 : c0 ≠ 0) {n : ℕ} {c : ℕ → E} (hcL : ∀ j, c j / c0 ^ j ∈ L)
    (heq : w ^ n + ∑ i ∈ Finset.range n, c (n - i) * w ^ i = 0) : w / c0 ∈ L := by
  classical
  let d : ℕ → L := fun i => ⟨c (n - i) / c0 ^ (n - i), hcL (n - i)⟩
  let p : Polynomial L := Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (d i) * Polynomial.X ^ i
  have hdeg : (∑ i ∈ Finset.range n, Polynomial.C (d i) * Polynomial.X ^ i).degree < ((n : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 (fun i hi => lt_of_le_of_lt
      (Polynomial.degree_C_mul_X_pow_le i (d i)) ?_)
    exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)
  have hmon : p.Monic := Polynomial.monic_X_pow_add hdeg
  have hev : Polynomial.aeval (w / c0) p = 0 := by
    have e1 : Polynomial.aeval (w / c0) p =
        (w / c0) ^ n + ∑ i ∈ Finset.range n, c (n - i) / c0 ^ (n - i) * (w / c0) ^ i := by
      simp [p, d, Polynomial.aeval_def, Polynomial.eval₂_finsetSum]
    have e2 : (w / c0) ^ n + ∑ i ∈ Finset.range n, c (n - i) / c0 ^ (n - i) * (w / c0) ^ i =
        (w ^ n + ∑ i ∈ Finset.range n, c (n - i) * w ^ i) / c0 ^ n := by
      rw [add_div, Finset.sum_div, div_pow]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ n := (Finset.mem_range.1 hi).le
      have hpow : c0 ^ n = c0 ^ (n - i) * c0 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      rw [hpow, div_pow]
      field_simp
    rw [e1, e2, heq, zero_div]
  exact hL _ ⟨w, hw, c0, hc0L, hc0, rfl⟩ ⟨p, hmon, by rw [← Polynomial.aeval_def]; exact hev⟩

theorem exists_awayE_of_fg_le_locE {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {A : Subalgebra k E} (hA : A.FG)
    (hAL : A ≤ Stages.locE B Q) : ∃ b ∈ B, b ∉ Stages.idealSet Q ∧ A ≤ Stages.awayE B b := by
  classical
  obtain ⟨t, rfl⟩ := hA
  have key : ∀ s : Finset E, (↑s : Set E) ⊆ Stages.locE B Q →
      ∃ b ∈ B, b ∉ Stages.idealSet Q ∧ (↑s : Set E) ⊆ Stages.awayE B b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, B.one_mem, fun h => ?_, by simp⟩
      rw [mem_idealSet_iff_mem_ideal Q B.one_mem] at h
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h)
    | insert z s' _ ih =>
      intro hs
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨b, hb, hbQ, hsub⟩ := ih hs.2
      obtain ⟨a, d, hd, hz⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hs.1
      have hbQ' : (⟨b, hb⟩ : B) ∉ Q := fun h => hbQ ((mem_idealSet_iff_mem_ideal Q hb).2 h)
      have hbd : (⟨b, hb⟩ : B) * d ∉ Q := fun h => (hQ.mem_or_mem h).elim hbQ' hd
      have hb0 : b ≠ 0 := by
        rintro rfl; exact hbQ' (by
          have : (⟨0, hb⟩ : B) = 0 := rfl
          rw [this]; exact Q.zero_mem)
      have hd0 : (d : E) ≠ 0 := by
        intro h; apply hd
        have : d = 0 := Subtype.ext h
        rw [this]; exact Q.zero_mem
      refine ⟨b * d, B.mul_mem hb d.2, fun h => hbd ((mem_idealSet_iff_mem_ideal Q (B.mul_mem hb d.2)).1 h), ?_⟩
      have hinv : (b * d)⁻¹ ∈ Stages.awayE B (b * d) := Stages.inv_mem_awayE_self B _
      have hBle : B ≤ Stages.awayE B (b * d) := Stages.subalgebra_le_awayE B _
      have hbinv : b⁻¹ ∈ Stages.awayE B (b * d) := by
        have e : b⁻¹ = (d : E) * (b * d)⁻¹ := by field_simp
        rw [e]; exact Subalgebra.mul_mem _ (hBle d.2) hinv
      have hawle : Stages.awayE B b ≤ Stages.awayE B (b * d) := Stages.CentreLocus.awayE_le_of_inv_mem hBle hbinv
      rw [Finset.coe_insert, Set.insert_subset_iff]
      refine ⟨?_, fun w hw => hawle (hsub hw)⟩
      have e : z = (a : E) * b * (b * d)⁻¹ := by rw [hz]; field_simp
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hBle a.2) (hBle hb)) hinv
  obtain ⟨b, hb, hbQ, hsub⟩ := key t (fun z hz => hAL (Algebra.subset_adjoin hz))
  exact ⟨b, hb, hbQ, Algebra.adjoin_le hsub⟩

variable (K : IntermediateField k E)

theorem exists_point_under_prime_of_isSystemChart {Y : Model k K} {CS : Stages.ChartFamily k E} (hCov : Stages.CoversCoarse K Y CS) {B : Subalgebra k E}
    (hSy : Stages.IsSystemChart K CS B) (Q : Ideal B) (hQ : Q.IsPrime) : ∃ R ∈ Y, Stages.LiesOverPoint K B Q R := by
  obtain ⟨c, σ, g, hg, hg0, hB⟩ := hSy
  subst hB
  have hmem : ∀ z : Stages.awayE (CS.chart c) g, σ (z : E) ∈ Stages.autImage K σ (Stages.awayE (CS.chart c) g) :=
    fun z => ⟨z, z.2, rfl⟩
  let ψ : Stages.awayE (CS.chart c) g →ₐ[k] Stages.autImage K σ (Stages.awayE (CS.chart c) g) :=
    ((σ.toAlgHom.restrictScalars k).comp (Stages.awayE (CS.chart c) g).val).codRestrict _ hmem
  let P₁ : Ideal (Stages.awayE (CS.chart c) g) := Q.comap ψ
  haveI := hQ
  have hP₁ : P₁.IsPrime := Ideal.IsPrime.comap ψ
  let P₂ : Ideal (CS.chart c) := P₁.comap (Subalgebra.inclusion (Stages.subalgebra_le_awayE (CS.chart c) g))
  haveI := hP₁
  have hP₂ : P₂.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨R, hR, hl⟩ := hCov.1 c P₂ hP₂
  have hloc := Stages.locE_awayE hg hg0 P₁ hP₁
  have hl₁ : Stages.LiesOverPoint K (Stages.awayE (CS.chart c) g) P₁ R := by
    unfold Stages.LiesOverPoint; rw [hloc]; exact hl
  exact ⟨R, hR, liesOver_of_autImage K σ hmem hQ hP₁ (fun z => Iff.rfl) hl₁⟩

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem span_subset_subalgebra {F : Type u} [Field F] [Algebra k F] (R : Subalgebra k F) (T : Set F) (U : Subalgebra k F)
    (hRU : R ≤ U) (hT : T ⊆ U) : ∀ z ∈ Submodule.span R T, z ∈ U := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact U.zero_mem
  | add x y _ _ hx hy => exact U.add_mem hx hy
  | smul r x _ hx => rw [Algebra.smul_def]; exact U.mul_mem (hRU r.2) hx

theorem span_div_mem_of_generators (R : Subalgebra k E) (T : Set E) (L : Subalgebra k E) (hRL : R ≤ L) (c : E)
    (hT : ∀ t ∈ T, t / c ∈ L) : ∀ z ∈ Submodule.span R T, z / c ∈ L := by
  intro z hz
  exact (Submodule.span_le.2 (fun t ht => hT t ht) : Submodule.span R T ≤ divMemSubmodule R L hRL c) hz

theorem span_div_mem_of_generators_in_subfield {K : IntermediateField k E} (R : Subalgebra k K) (T : Set K) (L : Subalgebra k E)
    (hRL : ∀ r : K, r ∈ R → ((r : K) : E) ∈ L) (c : E) (hT : ∀ t ∈ T, ((t : K) : E) / c ∈ L) :
    ∀ z ∈ Submodule.span R T, ((z : K) : E) / c ∈ L := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy =>
    have e : (((x + y : K)) : E) / c = ((x : K) : E) / c + ((y : K) : E) / c := by
      rw [← add_div]; rfl
    rw [e]; exact L.add_mem hx hy
  | smul r x _ hx =>
    have e : (((r • x : K)) : E) / c = ((r : K) : E) * (((x : K) : E) / c) := by
      show ((((r : K) * x : K)) : E) / c = _
      rw [MulMemClass.coe_mul, mul_div_assoc]
    rw [e]; exact L.mul_mem (hRL r r.2) hx

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem localEquationAssociatedToPower : LocalEquationAssociatedToPower K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' hh hhh B₁ Q₁ hQ₁ hB₁n hlo₁ Bi ph hBi hSy hBiB₁ hph hph0 hdiv
  have h0 : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  set Lc := Stages.locE B₁ Q₁ with hLc
  have hLice : Stages.IsIntClosedInFracE Lc := Stages.ice_locE_of_ice (Stages.isIntClosedInFracE_of_normal hB₁n) Q₁ hQ₁
  have hB₁L : B₁ ≤ Lc := fun z hz => InvariantIdeals.self_le_localizationAt B₁ Q₁ hz
  have hRp := hR.2.2.2.2.1
  obtain ⟨hIdl, hIdlc, hnbl, -, hicl, -⟩ := hRp.2 i hi
  set a : Fin (extendedListUpTo Yq Laq S (i + 1)).length := Fin.natAdd (Laq.pullback Yq).length (Fin.last i) with ha
  have hx0 : ((hh a : K) : E) ≠ 0 := (map_ne_zero K.val).2 (hhh a).1
  have hD : (extendedListUpTo Yq Laq S (i + 1)).divisor a = pullback (S.coarseSpace i) (S.coarseIdeal i) :=
    Fin.append_right (Laq.pullback Yq).divisor (exceptionalListUpTo S (i + 1)).divisor (Fin.last i)
  have hxspan : pullback (S.coarseSpace i) (S.coarseIdeal i) y' = spanIn y' {hh a} := by rw [← hD]; exact (hhh a).2

  obtain ⟨y₀, hy₀, hd₀⟩ := exists_dominated_of_mem_nbl' (hnbl ▸ hy'.1)
  have hlo₀ : Stages.LiesOverPoint K B₁ Q₁ y₀ :=
    ⟨le_trans (dominates_toE' K hd₀).1 hlo₁.1, (dominates_toE' K hd₀).2.trans hlo₁.2⟩
  obtain ⟨W, hWm, hWo⟩ := (hRp.1 i (by omega)).1
  have hWv : IsNormalVariety W := isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hWm
  have huniq : ∀ R ∈ S.coarseSpace i, Stages.LiesOverPoint K B₁ Q₁ R → R = y₀ := fun R hR hl =>
    pointsUnderPrimeEqual K W hWv R (hWo.1 hR) y₀ (hWo.1 hy₀) B₁ Q₁ hQ₁ hl hlo₀
  have hy'L : ∀ t : K, t ∈ y' → ((t : K) : E) ∈ Lc := fun t ht => hlo₁.1 ⟨t, ht, rfl⟩

  obtain ⟨A, hA, hy₀A, hAY⟩ := hWo.2 y₀ hy₀
  obtain ⟨SA, -, hSAA, -, hSA⟩ := hIdlc A hA hAY
  have hcy₀ : S.coarseIdeal i y₀ = spanIn y₀ SA := hSA y₀ hy₀A
  have hAy₀ : A ≤ y₀ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hy₀A
  have hcsub : ∀ f ∈ S.coarseIdeal i y₀, f ∈ spanIn y' {hh a} := by
    intro f hf; rw [← hxspan]; exact Submodule.subset_span ⟨y₀, hy₀, hd₀, hf⟩
  have hGsub : ∀ f, (∃ R ∈ S.coarseSpace i, Dominates y' R ∧ f ∈ S.coarseIdeal i R) → f ∈ S.coarseIdeal i y₀ := by
    rintro f ⟨R, hR, hdR, hf⟩
    have hlR : Stages.LiesOverPoint K B₁ Q₁ R :=
      ⟨le_trans (dominates_toE' K hdR).1 hlo₁.1, (dominates_toE' K hdR).2.trans hlo₁.2⟩
    rw [← huniq R hR hlR]; exact hf
  have hxc : hh a ∈ Submodule.span y' (S.coarseIdeal i y₀) := by
    have h1 : hh a ∈ spanIn y' {hh a} := Submodule.subset_span rfl
    rw [← hxspan] at h1
    exact Submodule.span_mono (fun f hf => hGsub f hf) h1
  have hcy₀y' : ∀ f ∈ S.coarseIdeal i y₀, f ∈ y' := by
    intro f hf; rw [hcy₀] at hf
    exact span_subset_subalgebra y₀ SA y' hd₀.1 (fun s hs => hd₀.1 (hAy₀ (hSAA hs))) f hf
  have hxy' : hh a ∈ y' := span_subset_subalgebra y' _ y' le_rfl hcy₀y' _ hxc
  have hxL : ((hh a : K) : E) ∈ Lc := hy'L _ hxy'

  obtain ⟨⟨I, hI⟩, -⟩ := hIdl.1 Bi hBi hSy
  have hJsub : ∀ f ∈ S.center i Bi, f ∈ Bi := by rw [hI]; rintro _ ⟨t, -, rfl⟩; exact t.2
  have hphB : ph ∈ Bi := hJsub ph hph
  have hBiL : Bi ≤ Lc := hBiB₁.trans hB₁L
  have hyL : ph ^ S.integralClosureExponent i ∈ Lc := pow_mem (hBiL hphB) _
  have hy0 : ph ^ S.integralClosureExponent i ≠ 0 := pow_ne_zero _ hph0
  have hyicl : ph ^ S.integralClosureExponent i ∈ integralClosureIdeal Bi (((Submodule.span Bi (S.center i Bi)) ^ (S.integralClosureExponent i) : Submodule Bi E) : Set E) ∩
      (Bi : Set E) := by
    refine ⟨⟨1, fun j => if j = 1 then -(ph ^ S.integralClosureExponent i) else 0, one_pos, ?_, by simp⟩, pow_mem hphB _⟩
    intro j
    by_cases hj : j = 1
    · subst hj; simp only [if_true, pow_one]
      exact Submodule.neg_mem _ (Submodule.subset_span (Submodule.pow_mem_pow _ (Submodule.subset_span hph) _))
    · simp only [hj, if_false]; exact Submodule.zero_mem _
  rw [← hicl Bi hBi hSy] at hyicl
  obtain ⟨n, c, -, hc, heq⟩ := hyicl.1
  set P₀ : Ideal Bi := Q₁.comap (Subalgebra.inclusion hBiB₁) with hP₀
  have hP₀p : P₀.IsPrime := Ideal.IsPrime.comap _
  have hpsP₀ : Stages.idealSet P₀ = Stages.idealSet Q₁ ∩ (Bi : Set E) := Stages.idealSet_comap_inclusion_eq_inter hBiB₁ Q₁
  have hlocP₀ : Stages.locE Bi P₀ ≤ Lc := (dominates_localizationAt_comap hBiB₁ hQ₁).1
  have hidl : ∀ z ∈ Stages.idealOnChart K (S.coarseSpace i) (S.coarseIdeal i) Bi, z / ((hh a : K) : E) ∈ Lc := by
    rintro z ⟨-, hzQ⟩
    refine span_div_mem_of_generators (Stages.locE Bi P₀) _ Lc hlocP₀ _ ?_ z (hzQ P₀ hP₀p)
    rintro _ ⟨f, ⟨R, hR, hlR, hf⟩, rfl⟩
    have hlR₁ : Stages.LiesOverPoint K B₁ Q₁ R := liesOver_of_le_of_inter_eq K hBiB₁ hQ₁ hpsP₀.symm hlR
    rw [huniq R hR hlR₁] at hf
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hcsub f hf)
    rw [← ht]
    have e : (((t • hh a : K)) : E) / ((hh a : K) : E) = ((t : K) : E) := by
      rw [Subalgebra.smul_def]
      show ((t : K) : E) * ((hh a : K) : E) / ((hh a : K) : E) = ((t : K) : E)
      field_simp
    rw [e]; exact hy'L t t.2
  have hM : Submodule.span Bi (Stages.idealOnChart K (S.coarseSpace i) (S.coarseIdeal i) Bi) ≤ divMemSubmodule Bi Lc hBiL ((hh a : K) : E) :=
    Submodule.span_le.2 (fun z hz => hidl z hz)
  have hcL : ∀ j, c j / ((hh a : K) : E) ^ j ∈ Lc := fun j => pow_le_divMemSubmodule hBiL hx0 _ hM j (hc j)
  have hAres : ph ^ S.integralClosureExponent i / ((hh a : K) : E) ∈ Lc := div_mem_of_integral_equation hLice hyL hxL hx0 hcL heq

  obtain ⟨R₀, hR₀, hlR₀⟩ := exists_point_under_prime_of_isSystemChart K (hRp.1 i (by omega)).2.2.1 hSy P₀ hP₀p
  have hR₀eq : R₀ = y₀ := huniq R₀ hR₀ (liesOver_of_le_of_inter_eq K hBiB₁ hQ₁ hpsP₀.symm hlR₀)
  rw [hR₀eq] at hlR₀
  have hAloc : Statement.mapToExtension K A ≤ Stages.locE Bi P₀ := (Subalgebra.map_mono hAy₀).trans hlR₀.1
  obtain ⟨b, hbB, hbP, hAb⟩ := exists_awayE_of_fg_le_locE hP₀p (hA.1.map K.val) hAloc
  have hb0 : b ≠ 0 := by rintro rfl; exact hbP (Stages.zero_mem_idealSet P₀)
  have hbQ₁ : b ∉ Stages.idealSet Q₁ := fun h => hbP (by rw [hpsP₀]; exact ⟨h, hbB⟩)
  have hbinvL : b⁻¹ ∈ Lc := InvariantIdeals.inv_mem_localizationAt_of_not_mem ⟨b, hBiB₁ hbB⟩ (fun h => hbQ₁ ⟨_, h, rfl⟩)
  have hBbL : Stages.awayE Bi b ≤ Lc := Stages.CentreLocus.awayE_le_of_inv_mem hBiL hbinvL
  have hBbEt : Stages.IsEtaleChart K (S.charts i) (Stages.awayE Bi b) := Stages.CentreLocus.isEtaleChart_awayE K hBi hbB hb0
  have hBbSy : Stages.IsSystemChart K (S.charts i) (Stages.awayE Bi b) := Stages.IsSystemChart.awayE K hSy hbB hb0
  have hjBb : S.center i (Stages.awayE Bi b) = spanIn (Stages.awayE Bi b) (S.center i Bi) := hIdl.2.1.1 Bi hBi hSy b hbB hb0
  have hjBbL : Submodule.span (Stages.awayE Bi b) (S.center i (Stages.awayE Bi b)) ≤ divMemSubmodule _ Lc hBbL ph := by
    refine Submodule.span_le.2 (fun z hz => ?_)
    rw [hjBb] at hz
    exact span_div_mem_of_generators _ (S.center i Bi) Lc hBbL ph (fun f hf => hB₁L (hdiv f hf)) z hz
  have hIL : ((Submodule.span (Stages.awayE Bi b) (S.center i (Stages.awayE Bi b))) ^ (S.integralClosureExponent i) :
      Submodule (Stages.awayE Bi b) E) ≤ divMemSubmodule _ Lc hBbL (ph ^ S.integralClosureExponent i) :=
    pow_le_divMemSubmodule hBbL hph0 _ hjBbL (S.integralClosureExponent i)
  have hs : ∀ s ∈ SA, ((s : K) : E) / ph ^ S.integralClosureExponent i ∈ Lc := by
    intro s hsSA
    have hsA : s ∈ A := hSAA hsSA
    have hsBb : ((s : K) : E) ∈ Stages.awayE Bi b := hAb ⟨s, hsA, rfl⟩
    have hsidl : ((s : K) : E) ∈ Stages.idealOnChart K (S.coarseSpace i) (S.coarseIdeal i) (Stages.awayE Bi b) := by
      refine ⟨hsBb, fun Q' hQ' => ?_⟩
      obtain ⟨R', hR', hlR'⟩ := exists_point_under_prime_of_isSystemChart K (hRp.1 i (by omega)).2.2.1 hBbSy Q' hQ'
      obtain ⟨p, hp, hlp⟩ := liesOver_of_toE_le K hAb hQ'
      have hR'eq : R' = Desingularization.LogRegularModels.localizationAt A p :=
        pointsUnderPrimeEqual K W hWv R' (hWo.1 hR') _ (hWo.1 (hAY ⟨p, hp, rfl⟩)) _ Q' hQ' hlR' hlp
      have hsc : s ∈ S.coarseIdeal i R' := by
        rw [hSA R' ⟨p, hp, hR'eq⟩]
        exact Submodule.subset_span hsSA
      exact Submodule.subset_span ⟨s, ⟨R', hR', hlR', hsc⟩, rfl⟩
    have h1 : ((s : K) : E) ∈ integralClosureIdeal (Stages.awayE Bi b) (Stages.idealOnChart K (S.coarseSpace i) (S.coarseIdeal i) (Stages.awayE Bi b)) ∩
        (Stages.awayE Bi b : Set E) := by
      refine ⟨⟨1, fun j => if j = 1 then -((s : K) : E) else 0, one_pos, ?_, by simp⟩, hsBb⟩
      intro j
      by_cases hj : j = 1
      · subst hj; simp only [if_true, pow_one]
        exact Submodule.neg_mem _ (Submodule.subset_span hsidl)
      · simp only [hj, if_false]; exact Submodule.zero_mem _
    rw [hicl _ hBbEt hBbSy] at h1
    obtain ⟨n', c', -, hc', heq'⟩ := h1.1
    have hM' : Submodule.span (Stages.awayE Bi b) ((((Submodule.span (Stages.awayE Bi b)
        (S.center i (Stages.awayE Bi b))) ^ (S.integralClosureExponent i) : Submodule (Stages.awayE Bi b) E)) : Set E) ≤
        divMemSubmodule _ Lc hBbL (ph ^ S.integralClosureExponent i) := by
      rw [Submodule.span_eq]; exact hIL
    have hc'L : ∀ j, c' j / (ph ^ S.integralClosureExponent i) ^ j ∈ Lc := fun j => pow_le_divMemSubmodule hBbL hy0 _ hM' j (hc' j)
    have hsL : ((s : K) : E) ∈ Lc := hy'L s (hd₀.1 (hAy₀ hsA))
    exact div_mem_of_integral_equation hLice hsL hyL hy0 hc'L heq'
  have hcy : ∀ f ∈ S.coarseIdeal i y₀, ((f : K) : E) / ph ^ S.integralClosureExponent i ∈ Lc := by
    intro f hf; rw [hcy₀] at hf
    exact span_div_mem_of_generators_in_subfield y₀ SA Lc (fun r hr => hy'L r (hd₀.1 hr)) _ hs f hf
  exact ⟨hAres, span_div_mem_of_generators_in_subfield y' (S.coarseIdeal i y₀) Lc hy'L _ hcy _ hxc⟩

end Foliation.AllRanks.Global.FieldCriterion
