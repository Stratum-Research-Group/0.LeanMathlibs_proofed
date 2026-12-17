import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras
import Foliation.AllRanks.Global.Stages.InvariantMaximum
import Foliation.AllRanks.Global.InvariantIdeals.ReesValuationsOfStableIdeals
import Foliation.Compat.Algebra.ValuativeBlowupProperties

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {x : E} : x ∈ idealSet Q ↔ ∃ h : x ∈ B, (⟨x, h⟩ : B) ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hq⟩
    exact ⟨_, hq, rfl⟩

theorem idealSet_subset {B : Subalgebra k E} (Q : Ideal B) : idealSet Q ⊆ (B : Set E) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem mul_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {a x : E} (ha : a ∈ B) (hx : x ∈ idealSet Q) : a * x ∈ idealSet Q := by
  obtain ⟨hxB, hxQ⟩ := mem_idealSet.1 hx
  exact mem_idealSet.2 ⟨B.mul_mem ha hxB, Q.mul_mem_left (⟨a, ha⟩ : B) hxQ⟩

theorem add_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {x y : E} (hx : x ∈ idealSet Q) (hy : y ∈ idealSet Q) :
    x + y ∈ idealSet Q := by
  obtain ⟨hxB, hxQ⟩ := mem_idealSet.1 hx
  obtain ⟨hyB, hyQ⟩ := mem_idealSet.1 hy
  exact mem_idealSet.2 ⟨B.add_mem hxB hyB, Q.add_mem hxQ hyQ⟩

theorem zero_mem_idealSet {B : Subalgebra k E} (Q : Ideal B) : (0 : E) ∈ idealSet Q :=
  ⟨0, Q.zero_mem, rfl⟩

theorem one_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (1 : E) ∉ idealSet Q := by
  intro h
  obtain ⟨_, h1⟩ := mem_idealSet.1 h
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1)

theorem mem_or_mem_of_mul_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {a x : E} (ha : a ∈ B) (hx : x ∈ B)
    (h : a * x ∈ idealSet Q) : a ∈ idealSet Q ∨ x ∈ idealSet Q := by
  obtain ⟨_, hq⟩ := mem_idealSet.1 h
  have : (⟨a, ha⟩ : B) * ⟨x, hx⟩ ∈ Q := hq
  rcases hQ.mem_or_mem this with h1 | h1
  · exact Or.inl (mem_idealSet.2 ⟨ha, h1⟩)
  · exact Or.inr (mem_idealSet.2 ⟨hx, h1⟩)

theorem mem_idealSet_of_pow_mul_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {g x : E} (hg : g ∈ B) (hx : x ∈ B)
    (hgQ : g ∉ idealSet Q) (n : ℕ) (h : g ^ n * x ∈ idealSet Q) : x ∈ idealSet Q := by
  induction n with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    rw [pow_succ, mul_comm (g ^ m) g, mul_assoc] at h
    rcases mem_or_mem_of_mul_mem_idealSet hQ hg (B.mul_mem (B.pow_mem hg m) hx) h with h1 | h1
    · exact absurd h1 hgQ
    · exact h1

theorem not_mem_idealSet_of_inv_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {g : E} (hg : g ∈ B)
    (hgi : g⁻¹ ∈ B) (hg0 : g ≠ 0) : g ∉ idealSet Q := by
  intro h
  apply CoarseIdeal.one_not_mem_idealSet hQ
  have := CoarseIdeal.mul_mem_idealSet (Q := Q) hgi h
  rwa [inv_mul_cancel₀ hg0] at this

theorem spanIn_subset_idealSet {C : Subalgebra k E} {P : Ideal C} {S : Set E} (hS : S ⊆ idealSet P) :
    spanIn C S ⊆ idealSet P := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact CoarseIdeal.zero_mem_idealSet P
  | add x y _ _ hx hy => exact add_mem_idealSet hx hy
  | smul c x _ hx =>
    rw [Subalgebra.smul_def]
    exact CoarseIdeal.mul_mem_idealSet c.2 hx

theorem mem_spanIn {C : Subalgebra k E} {S : Set E} {x : E} (hx : x ∈ S) : x ∈ spanIn C S :=
  Submodule.subset_span hx

theorem awayE_le {A C : Subalgebra k E} {f : E} (hA : A ≤ C) (hf : f⁻¹ ∈ C) : awayE A f ≤ C := by
  show Algebra.adjoin k ((A : Set E) ∪ {f⁻¹}) ≤ C
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hA hx
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hf

theorem awayE_mono {A B : Subalgebra k E} (h : A ≤ B) (f : E) : awayE A f ≤ awayE B f :=
  awayE_le (h.trans (subalgebra_le_awayE B f)) (inv_mem_awayE_self B f)

theorem awayE_comm_le (A : Subalgebra k E) (f g : E) : awayE (awayE A f) g ≤ awayE (awayE A g) f :=
  awayE_le (awayE_le ((subalgebra_le_awayE A g).trans (subalgebra_le_awayE _ f)) (inv_mem_awayE_self _ f))
    (subalgebra_le_awayE _ f (inv_mem_awayE_self A g))

theorem awayE_comm (A : Subalgebra k E) (f g : E) : awayE (awayE A f) g = awayE (awayE A g) f :=
  le_antisymm (awayE_comm_le A f g) (awayE_comm_le A g f)

theorem isNormalDomE_awayE {B : Subalgebra k E} (hB : IsNormalDomE B) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) :
    IsNormalDomE (awayE B g) :=
  ⟨fg_of_isEtaleOver hB.1 (Stages.isEtaleOver_awayE B g hg hg0), isIntClosedInFracE_awayE (isIntClosedInFracE_of_normal hB) hg hg0⟩

theorem fracE_mono {A B : Subalgebra k E} (h : A ≤ B) : fracE A ⊆ fracE B := by
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem isEtaleOver_trans {A B C : Subalgebra k E} (h1 : IsEtaleOver A B) (h2 : IsEtaleOver B C) : IsEtaleOver A C :=
  ⟨h1.1.trans h2.1, EtaleBaseChange.isEtaleInclusion_trans h1.1 h2.1 h1.2 h2.2⟩

theorem isEtaleOver_awayE {A C : Subalgebra k E} (h : IsEtaleOver A C) {f : E} (hf : f ∈ A) (hf0 : f ≠ 0) :
    IsEtaleOver (awayE A f) (awayE C f) :=
  ⟨awayE_mono h.1 f, EtaleBaseChange.isEtaleInclusion_subalgebraAway_mono h.1 f hf hf0 h.2⟩

theorem mem_awayE_of_mem {A : Subalgebra k E} {f x : E} (hx : x ∈ A) : x ∈ awayE A f := subalgebra_le_awayE A f hx

theorem exists_prime_awayE_of_not_mem (B : Subalgebra k E) {g : E} (hg : g ∈ B) (hg0 : g ≠ 0) {Q : Ideal B} (hQ : Q.IsPrime)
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
        exact add_mem_idealSet (CoarseIdeal.mul_mem_idealSet (B.pow_mem hg m) h1) (CoarseIdeal.mul_mem_idealSet (B.pow_mem hg n) h2)
      zero_mem' := ⟨0, by simpa using CoarseIdeal.zero_mem_idealSet Q⟩
      smul_mem' := by
        rintro c y ⟨n, h1⟩
        obtain ⟨a, ha, m, hc⟩ := exists_eq_div_pow_of_mem_awayE B g hg c.2
        refine ⟨m + n, ?_⟩
        have e : g ^ (m + n) * ((c • y : awayE B g) : E) = a * (g ^ n * (y : E)) := by
          rw [smul_eq_mul, Subalgebra.coe_mul, hc, pow_add]
          field_simp
        rw [e]
        exact CoarseIdeal.mul_mem_idealSet ha h1 }
  have hmem : ∀ y : awayE B g, y ∈ Q3 ↔ ∃ n : ℕ, g ^ n * (y : E) ∈ idealSet Q := fun y => Iff.rfl
  have hprime : Q3.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : awayE B g) ∈ Q3 := by rw [htop]; exact Submodule.mem_top
      obtain ⟨n, hn⟩ := (hmem 1).1 h1
      have hn' : g ^ n * 1 ∈ idealSet Q := hn
      exact CoarseIdeal.one_not_mem_idealSet hQ (mem_idealSet_of_pow_mul_mem hQ hg B.one_mem hgQ n hn')
    · intro y z hyz
      obtain ⟨N, hN⟩ := (hmem _).1 hyz
      obtain ⟨a, ha, m, hy⟩ := exists_eq_div_pow_of_mem_awayE B g hg y.2
      obtain ⟨a', ha', m', hz⟩ := exists_eq_div_pow_of_mem_awayE B g hg z.2
      have e : g ^ (m + m') * (g ^ N * ((y * z : awayE B g) : E)) = g ^ N * (a * a') := by
        rw [Subalgebra.coe_mul, hy, hz, pow_add]
        field_simp
      have h1 : g ^ N * (a * a') ∈ idealSet Q := by
        rw [← e]; exact CoarseIdeal.mul_mem_idealSet (B.pow_mem hg _) hN
      have h2 : a * a' ∈ idealSet Q := mem_idealSet_of_pow_mul_mem hQ hg (B.mul_mem ha ha') hgQ N h1
      rcases mem_or_mem_of_mul_mem_idealSet hQ ha ha' h2 with h3 | h3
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
    obtain ⟨hyB, hyQ⟩ := mem_idealSet.1 hy
    exact ⟨hyB, (hmem ⟨y, hyB⟩).1 hyQ⟩
  · rintro ⟨hyB, h⟩
    exact mem_idealSet.2 ⟨hyB, (hmem ⟨y, hyB⟩).2 h⟩

theorem idealSet_inter_eq_of_prime_awayE {B : Subalgebra k E} {g : E} (hg : g ∈ B) {Q : Ideal B} (hQ : Q.IsPrime)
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
      obtain ⟨hyB', hyQ⟩ := mem_idealSet.1 hy
      exact ⟨⟨y, hyB⟩, hyQ, rfl⟩
  obtain ⟨c, σ, B'', Q'', hQ''p, hBB'', hσ, hB''n, htr, het1, het2⟩ := hBQ Q hQ
  have hgB'' : g ∈ B'' := hBB'' hg
  have hgQ' : g ∉ idealSet Q' :=
    CoarseIdeal.not_mem_idealSet_of_inv_mem hQ' (subalgebra_le_awayE B g hg) (inv_mem_awayE_self B g) hg0
  have hgQ'' : g ∉ idealSet Q'' := by
    intro h
    have h1 : g ∈ idealSet Q'' ∩ (B : Set E) := ⟨h, hg⟩
    rw [htr, hQset] at h1
    exact hgQ' h1.1
  obtain ⟨Q3, hQ3p, hQ3⟩ := exists_prime_awayE_of_not_mem B'' hgB'' hg0 hQ''p hgQ''
  have htr3 := idealSet_inter_eq_of_prime_awayE hgB'' hQ''p hgQ'' hQ3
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
        rw [← e, mul_comm]; exact CoarseIdeal.mul_mem_idealSet (B''.pow_mem hgB'' m) hn
      have h2 : b ∈ idealSet Q'' := mem_idealSet_of_pow_mul_mem hQ''p hgB'' (hBB'' hb) hgQ'' n h1
      have h3 : b ∈ idealSet Q'' ∩ (B : Set E) := ⟨h2, hb⟩
      rw [htr, hQset] at h3
      rw [div_eq_mul_inv, mul_comm, ← inv_pow]
      exact CoarseIdeal.mul_mem_idealSet ((awayE B g).pow_mem (inv_mem_awayE_self B g) m) h3.1
    · intro hy
      have hyB' : y ∈ awayE B g := idealSet_subset Q' hy
      obtain ⟨b, hb, m, hbm⟩ := exists_eq_div_pow_of_mem_awayE B g hg hyB'
      have hb' : g ^ m * y = b := by rw [hbm]; field_simp
      have h1 : b ∈ idealSet Q' := by
        rw [← hb']; exact CoarseIdeal.mul_mem_idealSet ((awayE B g).pow_mem (subalgebra_le_awayE B g hg) m) hy
      have h2 : b ∈ idealSet Q'' := by
        have h3 : b ∈ idealSet Q'' ∩ (B : Set E) := by rw [htr, hQset]; exact ⟨h1, hb⟩
        exact h3.1
      exact ⟨(hQ3 y).2 ⟨awayE_mono hBB'' g hyB', m, by rw [hb']; exact h2⟩, hyB'⟩
  · obtain ⟨-, h, hhB'', hhQ'', het⟩ := het1
    refine ⟨awayE_mono hBB'' g, h, subalgebra_le_awayE _ _ hhB'', hnot h hhB'' hhQ'', ?_⟩
    rw [CoarseIdeal.awayE_comm]
    exact CoarseIdeal.isEtaleOver_awayE het hg hg0
  · obtain ⟨-, h, hhB'', hhQ'', het⟩ := het2
    refine ⟨hσ.trans (subalgebra_le_awayE B'' g), h, subalgebra_le_awayE _ _ hhB'', hnot h hhB'' hhQ'', ?_⟩
    rw [CoarseIdeal.awayE_comm]
    have h0 : h ≠ 0 := by
      rintro rfl; exact hhQ'' (CoarseIdeal.zero_mem_idealSet Q'')
    exact CoarseIdeal.isEtaleOver_trans het (Stages.isEtaleOver_awayE (awayE B'' h) g (subalgebra_le_awayE _ _ hgB'') hg0)

theorem isUnit_subring_iff_inv_mem {S : Subring E} {f : E} (hf : f ∈ S) :
    IsUnit (⟨f, hf⟩ : S) ↔ (f ≠ 0 ∧ f⁻¹ ∈ S) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : f * (((u⁻¹ : Sˣ) : S) : E) = 1 := by
      have h := congrArg (fun z : S => (z : E)) u.mul_inv
      have hu' : ((u : S) : E) = f := by rw [hu]
      simp only [Subring.coe_mul, Subring.coe_one, hu'] at h
      exact h
    refine ⟨?_, ?_⟩
    · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]; exact (((u⁻¹ : Sˣ) : S)).2
  · rintro ⟨h0, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem div_mem_nonUnits_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∈ p)
    (hb : b ∉ p) : (a : E) / b ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p a.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem b hb)
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hinv
    have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
    have hd0 : (d : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hd
    have ha0 : (a : E) ≠ 0 := by
      intro h; apply h0; rw [h, zero_div]
    have e : (b : E) * d = a * c := by
      rw [inv_div, div_eq_div_iff ha0 hd0] at hcd
      linear_combination hcd
    have e' : b * d = a * c := Subtype.ext (by simpa using e)
    have hmem : b * d ∈ p := by rw [e']; exact p.mul_mem_right c ha
    rcases hp.mem_or_mem hmem with h | h
    · exact hb h
    · exact hd h

theorem exists_div_of_mem_nonUnits_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {x : E}
    (hx : x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt A p)) : ∃ a b : A, a ∈ p ∧ b ∉ p ∧ x = (a : E) / b := by
  obtain ⟨hxR, hxU⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hp).1 hxR
  refine ⟨a, b, ?_, hb, rfl⟩
  by_contra ha
  apply hxU
  have ha0 : (a : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem ha
  have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
  refine ⟨hxR, div_ne_zero ha0 hb0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact (Desingularization.LogRegularModels.localizationAt A p).mul_mem (InvariantIdeals.self_le_localizationAt A p b.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem a ha)

variable (K : IntermediateField k E)

theorem mem_nonUnits_toE {R : Subalgebra k K} {x : K} (hx : x ∈ nonUnits R) : ((x : K) : E) ∈ nonUnits (Statement.mapToExtension K R) := by
  refine ⟨⟨x, hx.1, rfl⟩, fun hU => hx.2 ⟨hx.1, fun h0 => hU.2.1 (by rw [h0]; rfl), ?_⟩⟩
  obtain ⟨z, hz, hzeq⟩ := hU.2.2
  have hz' : z = x⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val x).symm
  rw [← hz']; exact hz

omit K in
theorem localizationAt_comap_le_localizationAt {A S : Subalgebra k E} (h : A ≤ S) (Q : Ideal S) :
    Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h)) ≤ Desingularization.LogRegularModels.localizationAt S Q := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact InvariantIdeals.self_le_localizationAt S Q (h hz)
  · exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨b, h b.2⟩ : S) hb

omit K in
theorem dominates_localizationAt_comap {A S : Subalgebra k E} (h : A ≤ S) {Q : Ideal S} (hQ : Q.IsPrime) :
    Dominates (Desingularization.LogRegularModels.localizationAt S Q) (Desingularization.LogRegularModels.localizationAt A (Q.comap (Subalgebra.inclusion h))) := by
  refine ⟨localizationAt_comap_le_localizationAt h Q, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_div_of_mem_nonUnits_localizationAt (Ideal.IsPrime.comap (Subalgebra.inclusion h)) hx
  exact div_mem_nonUnits_localizationAt hQ (a := Subalgebra.inclusion h a) (b := Subalgebra.inclusion h b) ha hb

omit K in
theorem idealSet_comap {B B₁ : Subalgebra k E} (h : B ≤ B₁) (Q₁ : Ideal B₁) :
    idealSet (Q₁.comap (Subalgebra.inclusion h)) = idealSet Q₁ ∩ (B : Set E) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨_, hz, rfl⟩, z.2⟩
  · rintro ⟨hy, hyB⟩
    obtain ⟨hyB', hyQ⟩ := mem_idealSet.1 hy
    exact ⟨⟨y, hyB⟩, hyQ, rfl⟩

omit K in
theorem ideal_eq_comap_of_idealSet {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B} {Q₁ : Ideal B₁}
    (htr : idealSet Q₁ ∩ (B : Set E) = idealSet Q) : Q = Q₁.comap (Subalgebra.inclusion h) := by
  ext b
  constructor
  · intro hb
    have hm : (b : E) ∈ idealSet Q₁ ∩ (B : Set E) := by rw [htr]; exact ⟨b, hb, rfl⟩
    obtain ⟨_, hyQ⟩ := mem_idealSet.1 hm.1
    exact hyQ
  · intro hb
    have hm : (b : E) ∈ idealSet Q₁ ∩ (B : Set E) := ⟨⟨_, hb, rfl⟩, b.2⟩
    rw [htr] at hm
    obtain ⟨_, hyQ⟩ := mem_idealSet.1 hm
    exact hyQ

theorem liesOver_of_le_of_idealSet_inter {B B₁ : Subalgebra k E} (h : B ≤ B₁) {Q : Ideal B}
    {Q₁ : Ideal B₁} (hQ₁ : Q₁.IsPrime) (htr : idealSet Q₁ ∩ (B : Set E) = idealSet Q) {R : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) : LiesOverPoint K B₁ Q₁ R := by
  have hQ := ideal_eq_comap_of_idealSet h htr
  subst hQ
  exact ⟨le_trans hl.1 (dominates_localizationAt_comap h hQ₁).1, hl.2.trans (dominates_localizationAt_comap h hQ₁).2⟩

theorem algEquiv_apply_coe_eq (σ : E ≃ₐ[K] E) (x : K) : σ (x : E) = x := σ.commutes x

theorem apply_mem_autImage {σ : E ≃ₐ[K] E} {B : Subalgebra k E} {x : E} (hx : x ∈ B) : σ x ∈ autImage K σ B :=
  Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem liesOver_autImage (σ : E ≃ₐ[K] E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime)
    {Q' : Ideal (autImage K σ B)} (hQ' : Q'.IsPrime) (hQQ' : idealSet Q' = σ '' idealSet Q) {R : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) : LiesOverPoint K (autImage K σ B) Q' R := by
  have hin : ∀ b : B, (b : E) ∈ idealSet Q → σ b ∈ idealSet Q' := fun b hb => by rw [hQQ']; exact ⟨_, hb, rfl⟩
  have hout : ∀ b : B, b ∉ Q → (⟨σ b, CoarseIdeal.apply_mem_autImage K b.2⟩ : autImage K σ B) ∉ Q' := by
    intro b hb hb'
    have : σ b ∈ idealSet Q' := ⟨_, hb', rfl⟩
    rw [hQQ'] at this
    obtain ⟨y, hy, hyb⟩ := this
    have : y = b := σ.injective hyb
    rw [this] at hy
    exact hb (by obtain ⟨_, h⟩ := mem_idealSet.1 hy; exact h)
  have h1 : ∀ x ∈ Desingularization.LogRegularModels.localizationAt B Q, σ x ∈ Desingularization.LogRegularModels.localizationAt (autImage K σ B) Q' := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hx
    rw [map_div₀]
    exact (InvariantIdeals.mem_localizationAt_iff_div hQ').2 ⟨⟨σ a, CoarseIdeal.apply_mem_autImage K a.2⟩, ⟨σ b, CoarseIdeal.apply_mem_autImage K b.2⟩, hout b hb, rfl⟩
  have h2 : ∀ x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt B Q), σ x ∈ nonUnits (Desingularization.LogRegularModels.localizationAt (autImage K σ B) Q') := by
    intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_div_of_mem_nonUnits_localizationAt hQ hx
    rw [map_div₀]
    have ha' : (⟨σ a, CoarseIdeal.apply_mem_autImage K a.2⟩ : autImage K σ B) ∈ Q' := by
      obtain ⟨_, h⟩ := mem_idealSet.1 (hin a ⟨a, ha, rfl⟩); exact h
    exact div_mem_nonUnits_localizationAt hQ' (a := ⟨σ a, CoarseIdeal.apply_mem_autImage K a.2⟩) (b := ⟨σ b, CoarseIdeal.apply_mem_autImage K b.2⟩) ha' (hout b hb)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := h1 _ (hl.1 ⟨x, hx, rfl⟩)
    convert this using 1 <;> first | rfl | exact (algEquiv_apply_coe_eq K σ x).symm
  · intro y hy
    have hy' := hy
    obtain ⟨⟨x, hx, rfl⟩, -⟩ := hy'
    have := h2 _ (hl.2 hy)
    convert this using 1 <;> first | rfl | exact (algEquiv_apply_coe_eq K σ x).symm

end Foliation.AllRanks.Global.Stages.CoarseIdeal

end
