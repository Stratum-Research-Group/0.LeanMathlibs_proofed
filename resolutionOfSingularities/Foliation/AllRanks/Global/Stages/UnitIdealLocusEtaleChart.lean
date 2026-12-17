import Foliation.AllRanks.Global.Stages.ChainChartFamilies
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CentreLocus

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_idealSet_iff {B : Subalgebra k E} {Q : Ideal B} {x : E} : x ∈ idealSet Q ↔ ∃ h : x ∈ B, (⟨x, h⟩ : B) ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hq⟩
    exact ⟨_, hq, rfl⟩

theorem idealSet_subset {B : Subalgebra k E} (Q : Ideal B) : idealSet Q ⊆ (B : Set E) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem mul_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {a x : E} (ha : a ∈ B) (hx : x ∈ idealSet Q) : a * x ∈ idealSet Q := by
  obtain ⟨hxB, hxQ⟩ := CentreLocus.mem_idealSet_iff.1 hx
  exact CentreLocus.mem_idealSet_iff.2 ⟨B.mul_mem ha hxB, Q.mul_mem_left (⟨a, ha⟩ : B) hxQ⟩

theorem add_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {x y : E} (hx : x ∈ idealSet Q) (hy : y ∈ idealSet Q) :
    x + y ∈ idealSet Q := by
  obtain ⟨hxB, hxQ⟩ := CentreLocus.mem_idealSet_iff.1 hx
  obtain ⟨hyB, hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hy
  exact CentreLocus.mem_idealSet_iff.2 ⟨B.add_mem hxB hyB, Q.add_mem hxQ hyQ⟩

theorem zero_mem_idealSet {B : Subalgebra k E} (Q : Ideal B) : (0 : E) ∈ idealSet Q :=
  ⟨0, Q.zero_mem, rfl⟩

theorem one_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (1 : E) ∉ idealSet Q := by
  intro h
  obtain ⟨_, h1⟩ := CentreLocus.mem_idealSet_iff.1 h
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)

theorem mem_or_mem_idealSet_of_mul_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {a x : E} (ha : a ∈ B) (hx : x ∈ B)
    (h : a * x ∈ idealSet Q) : a ∈ idealSet Q ∨ x ∈ idealSet Q := by
  obtain ⟨_, hq⟩ := CentreLocus.mem_idealSet_iff.1 h
  have : (⟨a, ha⟩ : B) * ⟨x, hx⟩ ∈ Q := hq
  rcases hQ.mem_or_mem this with h1 | h1
  · exact Or.inl (CentreLocus.mem_idealSet_iff.2 ⟨ha, h1⟩)
  · exact Or.inr (CentreLocus.mem_idealSet_iff.2 ⟨hx, h1⟩)

theorem mem_idealSet_of_pow_mul_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {g x : E} (hg : g ∈ B) (hx : x ∈ B)
    (hgQ : g ∉ idealSet Q) (n : ℕ) (h : g ^ n * x ∈ idealSet Q) : x ∈ idealSet Q := by
  induction n with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    rw [pow_succ, mul_comm (g ^ m) g, mul_assoc] at h
    rcases mem_or_mem_idealSet_of_mul_mem hQ hg (B.mul_mem (B.pow_mem hg m) hx) h with h1 | h1
    · exact absurd h1 hgQ
    · exact h1

theorem unit_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {g : E} (hg : g ∈ B)
    (hgi : g⁻¹ ∈ B) (hg0 : g ≠ 0) : g ∉ idealSet Q := by
  intro h
  apply CentreLocus.one_not_mem_idealSet hQ
  have := CentreLocus.mul_mem_idealSet (Q := Q) hgi h
  rwa [inv_mul_cancel₀ hg0] at this

theorem spanIn_subset_idealSet {C : Subalgebra k E} {P : Ideal C} {S : Set E} (hS : S ⊆ idealSet P) :
    spanIn C S ⊆ idealSet P := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact CentreLocus.zero_mem_idealSet P
  | add x y _ _ hx hy => exact add_mem_idealSet hx hy
  | smul c x _ hx =>
    rw [Subalgebra.smul_def]
    exact CentreLocus.mul_mem_idealSet c.2 hx

theorem mem_spanIn_of_mem {C : Subalgebra k E} {S : Set E} {x : E} (hx : x ∈ S) : x ∈ spanIn C S :=
  Submodule.subset_span hx

theorem awayE_le_of_inv_mem {A C : Subalgebra k E} {f : E} (hA : A ≤ C) (hf : f⁻¹ ∈ C) : awayE A f ≤ C := by
  show Algebra.adjoin k ((A : Set E) ∪ {f⁻¹}) ≤ C
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hA hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hf

theorem awayE_mono {A B : Subalgebra k E} (h : A ≤ B) (f : E) : awayE A f ≤ awayE B f :=
  CentreLocus.awayE_le_of_inv_mem (h.trans (subalgebra_le_awayE B f)) (inv_mem_awayE_self B f)

theorem awayE_comm_le (A : Subalgebra k E) (f g : E) : awayE (awayE A f) g ≤ awayE (awayE A g) f :=
  CentreLocus.awayE_le_of_inv_mem (CentreLocus.awayE_le_of_inv_mem ((subalgebra_le_awayE A g).trans (subalgebra_le_awayE _ f)) (inv_mem_awayE_self _ f))
    (subalgebra_le_awayE _ f (inv_mem_awayE_self A g))

theorem awayE_comm (A : Subalgebra k E) (f g : E) : awayE (awayE A f) g = awayE (awayE A g) f :=
  le_antisymm (awayE_comm_le A f g) (awayE_comm_le A g f)

theorem isNormalDomE_awayE {B : Subalgebra k E} (hB : IsNormalDomE B) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) :
    IsNormalDomE (awayE B g) :=
  ⟨fg_of_isEtaleOver hB.1 (isEtaleOver_awayE B g hg hg0), isIntClosedInFracE_awayE (isIntClosedInFracE_of_normal hB) hg hg0⟩

theorem fracE_mono {A B : Subalgebra k E} (h : A ≤ B) : fracE A ⊆ fracE B := by
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem isEtaleOver_trans {A B C : Subalgebra k E} (h1 : IsEtaleOver A B) (h2 : IsEtaleOver B C) : IsEtaleOver A C :=
  ⟨h1.1.trans h2.1, EtaleBaseChange.isEtaleInclusion_trans h1.1 h2.1 h1.2 h2.2⟩

theorem isEtaleOver_awayE_awayE {A C : Subalgebra k E} (h : IsEtaleOver A C) {f : E} (hf : f ∈ A) (hf0 : f ≠ 0) :
    IsEtaleOver (awayE A f) (awayE C f) :=
  ⟨awayE_mono h.1 f, EtaleBaseChange.isEtaleInclusion_subalgebraAway_mono h.1 f hf hf0 h.2⟩

theorem mem_awayE_of_mem {A : Subalgebra k E} {f x : E} (hx : x ∈ A) : x ∈ awayE A f := subalgebra_le_awayE A f hx

theorem exists_prime_awayE_over (B : Subalgebra k E) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) {Q : Ideal B} (hQ : Q.IsPrime)
    (hgQ : g ∉ idealSet Q) : ∃ Q3 : Ideal (awayE B g), Q3.IsPrime ∧
      ∀ y : E, (y ∈ idealSet Q3 ↔ y ∈ awayE B g ∧ ∃ n : ℕ, g ^ n * y ∈ idealSet Q) := by
  let Q3 : Ideal (awayE B g) :=
    { carrier := {y | ∃ n : ℕ, g ^ n * (y : E) ∈ idealSet Q}
      add_mem' := by
        rintro y1 y2 ⟨n, h1⟩ ⟨m, h2⟩
        refine ⟨n + m, ?_⟩
        have e : g ^ (n + m) * ((y1 + y2 : awayE B g) : E) = g ^ m * (g ^ n * (y1 : E)) + g ^ n * (g ^ m * (y2 : E)) := by
          push_cast; ring
        rw [e]
        exact add_mem_idealSet (CentreLocus.mul_mem_idealSet (B.pow_mem hg m) h1) (CentreLocus.mul_mem_idealSet (B.pow_mem hg n) h2)
      zero_mem' := ⟨0, by simpa using CentreLocus.zero_mem_idealSet Q⟩
      smul_mem' := by
        rintro c y ⟨n, h1⟩
        obtain ⟨a, ha, m, hc⟩ := exists_eq_div_pow_of_mem_awayE B g hg c.2
        refine ⟨m + n, ?_⟩
        have e : g ^ (m + n) * ((c • y : awayE B g) : E) = a * (g ^ n * (y : E)) := by
          rw [smul_eq_mul, Subalgebra.coe_mul, hc, pow_add]
          field_simp
        rw [e]
        exact CentreLocus.mul_mem_idealSet ha h1 }
  have hmem : ∀ y : awayE B g, y ∈ Q3 ↔ ∃ n : ℕ, g ^ n * (y : E) ∈ idealSet Q := fun y => Iff.rfl
  have hprime : Q3.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : awayE B g) ∈ Q3 := by rw [htop]; exact Submodule.mem_top
      obtain ⟨n, hn⟩ := (hmem 1).1 h1
      have hn' : g ^ n * 1 ∈ idealSet Q := hn
      exact CentreLocus.one_not_mem_idealSet hQ (mem_idealSet_of_pow_mul_mem hQ hg B.one_mem hgQ n hn')
    · intro y z hyz
      obtain ⟨N, hN⟩ := (hmem _).1 hyz
      obtain ⟨a, ha, m, hy⟩ := exists_eq_div_pow_of_mem_awayE B g hg y.2
      obtain ⟨a', ha', m', hz⟩ := exists_eq_div_pow_of_mem_awayE B g hg z.2
      have e : g ^ (m + m') * (g ^ N * ((y * z : awayE B g) : E)) = g ^ N * (a * a') := by
        rw [Subalgebra.coe_mul, hy, hz, pow_add]
        field_simp
      have h1 : g ^ N * (a * a') ∈ idealSet Q := by
        rw [← e]; exact CentreLocus.mul_mem_idealSet (B.pow_mem hg _) hN
      have h2 : a * a' ∈ idealSet Q := mem_idealSet_of_pow_mul_mem hQ hg (B.mul_mem ha ha') hgQ N h1
      rcases mem_or_mem_idealSet_of_mul_mem hQ ha ha' h2 with h3 | h3
      · left
        refine (hmem y).2 ⟨m, ?_⟩
        rw [hy, mul_div_cancel₀ _ (pow_ne_zero _ hg0)]
        exact h3
      · right
        refine (hmem z).2 ⟨m', ?_⟩
        rw [hz, mul_div_cancel₀ _ (pow_ne_zero _ hg0)]
        exact h3
  refine ⟨Q3, hprime, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨hyB, hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hy
    exact ⟨hyB, (hmem ⟨y, hyB⟩).1 hyQ⟩
  · rintro ⟨hyB, h⟩
    exact CentreLocus.mem_idealSet_iff.2 ⟨hyB, (hmem ⟨y, hyB⟩).2 h⟩

theorem prime_awayE_trace_eq {B : Subalgebra k E} {g : E} (hg : g ∈ B) {Q : Ideal B} (hQ : Q.IsPrime)
    (hgQ : g ∉ idealSet Q) {Q3 : Ideal (awayE B g)}
    (hQ3 : ∀ y : E, (y ∈ idealSet Q3 ↔ y ∈ awayE B g ∧ ∃ n : ℕ, g ^ n * y ∈ idealSet Q)) :
    idealSet Q3 ∩ (B : Set E) = idealSet Q := by
  ext y
  constructor
  · rintro ⟨hy, hyB⟩
    obtain ⟨-, n, hn⟩ := (hQ3 y).1 hy
    exact mem_idealSet_of_pow_mul_mem hQ hg hyB hgQ n hn
  · intro hy
    exact ⟨(hQ3 y).2 ⟨subalgebra_le_awayE B g (idealSet_subset Q hy), 0, by simpa using hy⟩, idealSet_subset Q hy⟩

theorem isEtaleChart_awayE (K : IntermediateField k E) {C : ChartFamily k E} {B : Subalgebra k E} (hB : IsEtaleChart K C B)
    {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) : IsEtaleChart K C (awayE B g) := by
  obtain ⟨hBn, hBK, hBQ⟩ := hB
  refine ⟨isNormalDomE_awayE hBn hg hg0, fun a => fracE_mono (subalgebra_le_awayE B g) (hBK a), ?_⟩
  intro Q' hQ'
  let Q : Ideal B := Q'.comap (Subalgebra.inclusion (subalgebra_le_awayE B g))
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hQset : idealSet Q = idealSet Q' ∩ (B : Set E) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨_, hz, rfl⟩, z.2⟩
    · rintro ⟨hy, hyB⟩
      obtain ⟨hyB', hyQ⟩ := CentreLocus.mem_idealSet_iff.1 hy
      exact ⟨⟨y, hyB⟩, hyQ, rfl⟩
  obtain ⟨c, σ, B'', Q'', hQ''p, hBB'', hσ, hB''n, htr, het1, het2⟩ := hBQ Q hQ
  have hgB'' : g ∈ B'' := hBB'' hg
  have hgQ' : g ∉ idealSet Q' :=
    unit_not_mem_idealSet hQ' (subalgebra_le_awayE B g hg) (inv_mem_awayE_self B g) hg0
  have hgQ'' : g ∉ idealSet Q'' := by
    intro h
    have h1 : g ∈ idealSet Q'' ∩ (B : Set E) := ⟨h, hg⟩
    rw [htr, hQset] at h1
    exact hgQ' h1.1
  obtain ⟨Q3, hQ3p, hQ3⟩ := exists_prime_awayE_over B'' hgB'' hg0 hQ''p hgQ''
  have htr3 := prime_awayE_trace_eq hgB'' hQ''p hgQ'' hQ3
  have hnot : ∀ h ∈ B'', h ∉ idealSet Q'' → h ∉ idealSet Q3 := by
    intro h hh hhQ hh3
    have : h ∈ idealSet Q3 ∩ (B'' : Set E) := ⟨hh3, hh⟩
    rw [htr3] at this
    exact hhQ this
  refine ⟨c, σ, awayE B'' g, Q3, hQ3p, awayE_mono hBB'' g, hσ.trans (subalgebra_le_awayE B'' g),
    isNormalDomE_awayE hB''n hgB'' hg0, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy3, hyB'⟩
      obtain ⟨b, hb, m, rfl⟩ := exists_eq_div_pow_of_mem_awayE B g hg hyB'
      obtain ⟨-, n, hn⟩ := (hQ3 _).1 hy3
      have e : g ^ n * (b / g ^ m) * g ^ m = g ^ n * b := by
        field_simp
      have h1 : g ^ n * b ∈ idealSet Q'' := by
        rw [← e, mul_comm]; exact CentreLocus.mul_mem_idealSet (B''.pow_mem hgB'' m) hn
      have h2 : b ∈ idealSet Q'' := mem_idealSet_of_pow_mul_mem hQ''p hgB'' (hBB'' hb) hgQ'' n h1
      have h3 : b ∈ idealSet Q'' ∩ (B : Set E) := ⟨h2, hb⟩
      rw [htr, hQset] at h3
      rw [div_eq_mul_inv, mul_comm, ← inv_pow]
      exact CentreLocus.mul_mem_idealSet ((awayE B g).pow_mem (inv_mem_awayE_self B g) m) h3.1
    · intro hy
      have hyB' : y ∈ awayE B g := idealSet_subset Q' hy
      obtain ⟨b, hb, m, hbm⟩ := exists_eq_div_pow_of_mem_awayE B g hg hyB'
      have hb' : g ^ m * y = b := by rw [hbm]; field_simp
      have h1 : b ∈ idealSet Q' := by
        rw [← hb']; exact CentreLocus.mul_mem_idealSet ((awayE B g).pow_mem (subalgebra_le_awayE B g hg) m) hy
      have h2 : b ∈ idealSet Q'' := by
        have h3 : b ∈ idealSet Q'' ∩ (B : Set E) := by rw [htr, hQset]; exact ⟨h1, hb⟩
        exact h3.1
      exact ⟨(hQ3 y).2 ⟨awayE_mono hBB'' g hyB', m, by rw [hb']; exact h2⟩, hyB'⟩
  · obtain ⟨-, h, hhB'', hhQ'', het⟩ := het1
    refine ⟨awayE_mono hBB'' g, h, subalgebra_le_awayE _ _ hhB'', hnot h hhB'' hhQ'', ?_⟩
    rw [CentreLocus.awayE_comm]
    exact CentreLocus.isEtaleOver_awayE_awayE het hg hg0
  · obtain ⟨-, h, hhB'', hhQ'', het⟩ := het2
    refine ⟨hσ.trans (subalgebra_le_awayE B'' g), h, subalgebra_le_awayE _ _ hhB'', hnot h hhB'' hhQ'', ?_⟩
    rw [CentreLocus.awayE_comm]
    have h0 : h ≠ 0 := by
      rintro rfl; exact hhQ'' (CentreLocus.zero_mem_idealSet Q'')
    exact CentreLocus.isEtaleOver_trans het (isEtaleOver_awayE (awayE B'' h) g (subalgebra_le_awayE _ _ hgB'') hg0)

theorem rootChart_one_one {B : Subalgebra k E} (hB : IsNormalDomE B) {J : Set E} (hJ : J ⊆ B) :
    rootChart B J 1 1 = B := by
  have h1 : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / 1) '' J) = B := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hx
      · simp only [div_one]; exact hJ hf
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h2 : ((B : Set E) ∪ {1}) = (B : Set E) :=
    Set.union_eq_left.2 (Set.singleton_subset_iff.2 B.one_mem)
  have key : ∀ C : Subalgebra k E, C = B →
      (integralClosure C E).restrictScalars k = (integralClosure B E).restrictScalars k := by
    rintro C rfl; rfl
  unfold rootChart
  rw [key _ h1, h2]
  exact normE_eq_self hB

end Foliation.AllRanks.Global.Stages.CentreLocus

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution CentreLocus

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem chainStepIsoWhereUnit_holds (Good : CoverGoodness k E) : ChainStepIsoWhereUnit Good := by
  intro _ _ _ K _ F X π V Y CS _ ρ n P _ S sys hS
  intro i hi B hB hBs g hg hg0 h1
  obtain ⟨-, -, -, -, -, hstep⟩ := hS
  obtain ⟨hIO, hroot, -⟩ := hstep i hi
  have hB' : IsEtaleChart K (S.charts i) (awayE B g) := isEtaleChart_awayE K hB hg hg0
  have hBs' : IsSystemChart K (S.charts i) (awayE B g) := hBs.awayE K hg hg0
  have hj : S.center i (awayE B g) = spanIn (awayE B g) (S.center i B) :=
    hIO.2.1.1 B hB hBs g hg hg0
  have h1' : (1 : E) ∈ S.center i (awayE B g) := by rw [hj]; exact h1
  have hR := hroot.2.2 (awayE B g) hB' hBs' 1 h1' one_ne_zero 1 (one_pow _)
  have hsub : S.center i (awayE B g) ⊆ (awayE B g : Set E) := by
    obtain ⟨⟨I, hI⟩, -⟩ := hIO.1 _ hB' hBs'
    rw [hI]
    exact idealSet_subset I
  rwa [CentreLocus.rootChart_one_one hB'.1 hsub] at hR

end Foliation.AllRanks.Global.Stages
