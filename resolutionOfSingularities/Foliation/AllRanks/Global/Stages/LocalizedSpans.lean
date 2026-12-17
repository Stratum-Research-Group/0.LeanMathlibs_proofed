import Foliation.AllRanks.Global.Stages.RootChartFibreEtaleProof
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitEtale
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem not_mem_idealSet_of_inv_mem {A : Subalgebra k E} {P : Ideal A} (hP : P.IsPrime) {x : E} (hx0 : x ≠ 0)
    (hxi : x⁻¹ ∈ A) : x ∉ idealSet P := by
  rintro ⟨y, hy, rfl⟩
  have hy0 : (y : E) ≠ 0 := hx0
  have h1 : (1 : A) = y * ⟨(y : E)⁻¹, hxi⟩ := Subtype.ext (by simp [hy0])
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (h1 ▸ P.mul_mem_right _ hy))

theorem mem_idealSet_iff {B : Subalgebra k E} (Q : Ideal B) (b : B) : (b : E) ∈ idealSet Q ↔ b ∈ Q := by
  constructor
  · rintro ⟨y, hy, hyb⟩
    rwa [show b = y from Subtype.ext hyb.symm]
  · intro h; exact ⟨b, h, rfl⟩

theorem exists_div_of_mem_locE {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {x : E} (hx : x ∈ locE B Q) :
    ∃ a ∈ B, ∃ b ∈ B, b ∉ idealSet Q ∧ x = a / b := by
  have h1 : (1 : E) ∉ idealSet Q := by
    rw [show (1 : E) = ((1 : B) : E) from rfl, mem_idealSet_iff]
    exact (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  have hmul : ∀ b b' : E, b ∈ B → b' ∈ B → b ∉ idealSet Q → b' ∉ idealSet Q → b * b' ∉ idealSet Q := by
    intro b b' hb hb' h h'
    rw [show b * b' = ((⟨b, hb⟩ * ⟨b', hb'⟩ : B) : E) from rfl, mem_idealSet_iff]
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · exact h ((mem_idealSet_iff Q ⟨b, hb⟩).2 hm)
    · exact h' ((mem_idealSet_iff Q ⟨b', hb'⟩).2 hm)
  have hne : ∀ b : E, b ∉ idealSet Q → b ≠ 0 := by
    intro b hb h0; subst h0; exact hb ⟨0, Q.zero_mem, rfl⟩
  change x ∈ Algebra.adjoin k _ at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨y, hy, 1, B.one_mem, h1, by rw [div_one]⟩
    · refine ⟨1, B.one_mem, b, b.2, fun h => hb ((mem_idealSet_iff Q b).1 h), by rw [one_div]⟩
  | algebraMap r => exact ⟨algebraMap k E r, B.algebraMap_mem r, 1, B.one_mem, h1, by rw [div_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hbQ, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', hbQ', rfl⟩ := hy
    refine ⟨a * b' + a' * b, B.add_mem (B.mul_mem ha hb') (B.mul_mem ha' hb), b * b', B.mul_mem hb hb',
      hmul b b' hb hb' hbQ hbQ', ?_⟩
    rw [div_add_div _ _ (hne b hbQ) (hne b' hbQ')]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hbQ, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', hbQ', rfl⟩ := hy
    exact ⟨a * a', B.mul_mem ha ha', b * b', B.mul_mem hb hb', hmul b b' hb hb' hbQ hbQ', by rw [div_mul_div_comm]⟩

theorem spanIn_mono_ring' {R R' : Subalgebra k E} (h : R ≤ R') (S : Set E) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : E), h a.2⟩ : R') • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem awayE_le_awayE_mul {B : Subalgebra k E} {h1 h2 : E} (hh1 : h1 ∈ B) (hh2 : h2 ∈ B) (h10 : h1 ≠ 0)
    (h20 : h2 ≠ 0) : awayE B h1 ≤ awayE B (h1 * h2) := by
  show Algebra.adjoin k _ ≤ _
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => subalgebra_le_awayE B _ hx) ?_)
  rintro _ rfl
  have : h1⁻¹ = h2 * (h1 * h2)⁻¹ := by field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (subalgebra_le_awayE B _ hh2) (inv_mem_awayE_self B _)

theorem exists_spanIn_awayE_of_spanIn_locE {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) (S : Set E) {x : E}
    (hx : x ∈ spanIn (locE B Q) S) : ∃ h ∈ B, h ∉ idealSet Q ∧ x ∈ spanIn (awayE B h) S := by
  have h1 : (1 : E) ∉ idealSet Q := by
    rw [show (1 : E) = ((1 : B) : E) from rfl, mem_idealSet_iff]
    exact (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  have hmul : ∀ b b' : E, b ∈ B → b' ∈ B → b ∉ idealSet Q → b' ∉ idealSet Q → b * b' ∉ idealSet Q := by
    intro b b' hb hb' h h'
    rw [show b * b' = ((⟨b, hb⟩ * ⟨b', hb'⟩ : B) : E) from rfl, mem_idealSet_iff]
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · exact h ((mem_idealSet_iff Q ⟨b, hb⟩).2 hm)
    · exact h' ((mem_idealSet_iff Q ⟨b', hb'⟩).2 hm)
  have hne : ∀ b : E, b ∉ idealSet Q → b ≠ 0 := by
    intro b hb h0; subst h0; exact hb ⟨0, Q.zero_mem, rfl⟩
  change x ∈ Submodule.span (locE B Q) S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, B.one_mem, h1, by rw [awayE_one]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨1, B.one_mem, h1, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨h, hh, hhQ, hx⟩ := hx
    obtain ⟨h', hh', hhQ', hy⟩ := hy
    refine ⟨h * h', B.mul_mem hh hh', hmul h h' hh hh' hhQ hhQ', ?_⟩
    have e1 := spanIn_mono_ring' (awayE_le_awayE_mul hh hh' (hne h hhQ) (hne h' hhQ')) S hx
    have e2 := spanIn_mono_ring' (show awayE B h' ≤ awayE B (h * h') by
      rw [mul_comm]; exact awayE_le_awayE_mul hh' hh (hne h' hhQ') (hne h hhQ)) S hy
    exact Submodule.add_mem _ e1 e2
  | smul a x _ hx =>
    obtain ⟨h, hh, hhQ, hx⟩ := hx
    obtain ⟨p, hp, q, hq, hqQ, hpq⟩ := exists_div_of_mem_locE hQ a.2
    refine ⟨h * q, B.mul_mem hh hq, hmul h q hh hq hhQ hqQ, ?_⟩
    have hx' := spanIn_mono_ring' (awayE_le_awayE_mul hh hq (hne h hhQ) (hne q hqQ)) S hx
    have ha : (a : E) ∈ awayE B (h * q) := by
      rw [hpq, div_eq_mul_inv]
      refine Subalgebra.mul_mem _ (subalgebra_le_awayE B _ hp) ?_
      have : q⁻¹ = h * (h * q)⁻¹ := by field_simp [hne h hhQ, hne q hqQ]
      rw [this]
      exact Subalgebra.mul_mem _ (subalgebra_le_awayE B _ hh) (inv_mem_awayE_self B _)
    have : a • x = (⟨(a : E), ha⟩ : awayE B (h * q)) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx'

theorem exists_spanIn_awayE_of_spanIn_locE_finset {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) (S : Set E) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ spanIn (locE B Q) S) :
    ∃ h ∈ B, h ∉ idealSet Q ∧ ∀ x ∈ T, x ∈ spanIn (awayE B h) S := by
  classical
  have h1 : (1 : E) ∉ idealSet Q := by
    rw [show (1 : E) = ((1 : B) : E) from rfl, mem_idealSet_iff]
    exact (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  have hne : ∀ b : E, b ∉ idealSet Q → b ≠ 0 := by
    intro b hb h0; subst h0; exact hb ⟨0, Q.zero_mem, rfl⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨1, B.one_mem, h1, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T haT ih =>
    obtain ⟨h, hh, hhQ, hall⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    obtain ⟨h', hh', hhQ', ha⟩ := exists_spanIn_awayE_of_spanIn_locE hQ S (hT a (Finset.mem_insert_self a T))
    have hmQ : h * h' ∉ idealSet Q := by
      rw [show h * h' = ((⟨h, hh⟩ * ⟨h', hh'⟩ : B) : E) from rfl, mem_idealSet_iff]
      intro hm
      rcases hQ.mem_or_mem hm with hm | hm
      · exact hhQ ((mem_idealSet_iff Q ⟨h, hh⟩).2 hm)
      · exact hhQ' ((mem_idealSet_iff Q ⟨h', hh'⟩).2 hm)
    refine ⟨h * h', B.mul_mem hh hh', hmQ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact spanIn_mono_ring' (show awayE B h' ≤ awayE B (h * h') by
        rw [mul_comm]; exact awayE_le_awayE_mul hh' hh (hne h' hhQ') (hne h hhQ)) S ha
    · exact spanIn_mono_ring' (awayE_le_awayE_mul hh hh' (hne h hhQ) (hne h' hhQ')) S (hall x hx)

theorem isEtaleOver_adjoin_roots_of_units [CharZero k] (R : Subalgebra k E) (hR : IsNormalDomE R) (U : Finset E) (rt : E → E) (e : ℕ)
    (he : 0 < e) (hU : ∀ u ∈ U, u ∈ R ∧ u⁻¹ ∈ R) (hrt : ∀ u ∈ U, rt u ^ e = u) :
    IsEtaleOver R (Algebra.adjoin k ((R : Set E) ∪ rt '' U)) ∧
      IsNormalDomE (Algebra.adjoin k ((R : Set E) ∪ rt '' U)) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have hA : Algebra.adjoin k ((R : Set E) ∪ rt '' ((∅ : Finset E) : Set E)) = R := by
      rw [Finset.coe_empty, Set.image_empty, Set.union_empty]; exact Algebra.adjoin_eq R
    rw [hA]
    refine ⟨?_, hR⟩
    have := isEtaleOver_awayE R 1 R.one_mem one_ne_zero
    rwa [awayE_one] at this
  | insert a U haU ih =>
    obtain ⟨hE1, hN1⟩ := ih (fun u hu => hU u (Finset.mem_insert_of_mem hu))
      (fun u hu => hrt u (Finset.mem_insert_of_mem hu))
    set R1 := Algebra.adjoin k ((R : Set E) ∪ rt '' (U : Set E)) with hR1
    have hRR1 : R ≤ R1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    obtain ⟨ha, hai⟩ := hU a (Finset.mem_insert_self a U)
    obtain ⟨hE2, hN2⟩ := adjoinUnitRootEtaleNormal k E R1 a (rt a) e hN1 (hRR1 ha) (hRR1 hai) he
      (hrt a (Finset.mem_insert_self a U))
    have heq : Algebra.adjoin k ((R : Set E) ∪ rt '' ((insert a U : Finset E) : Set E)) =
        Algebra.adjoin k ((R1 : Set E) ∪ {rt a}) := by
      apply le_antisymm
      · refine Algebra.adjoin_le ?_
        rintro x (hx | ⟨y, hy, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl (hRR1 hx))
        · rw [Finset.coe_insert, Set.mem_insert_iff] at hy
          rcases hy with rfl | hy
          · exact Algebra.subset_adjoin (Or.inr rfl)
          · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
      · refine Algebra.adjoin_le ?_
        rintro x (hx | hx)
        · refine (Algebra.adjoin_le ?_ : R1 ≤ _) hx
          rintro z (hz | ⟨y, hy, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl hz)
          · exact Algebra.subset_adjoin (Or.inr ⟨y, by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hy, rfl⟩)
        · rw [Set.mem_singleton_iff.mp hx]
          exact Algebra.subset_adjoin (Or.inr ⟨a, by rw [Finset.coe_insert]; exact Set.mem_insert _ _, rfl⟩)
    rw [heq]
    exact ⟨isEtaleOver_trans hE1 hE2, hN2⟩

theorem exists_finset_spanIn_eq {C : Subalgebra k E} (hC : C.FG) (jC : Set E) (hj : jC ⊆ C) :
    ∃ T : Finset E, (T : Set E) ⊆ jC ∧ ∀ R : Subalgebra k E, C ≤ R → spanIn R jC = spanIn R T := by
  classical
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  set s : Set C := Subtype.val ⁻¹' jC with hs
  have hfg : (Ideal.span s).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs's, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1 hfg
  refine ⟨s'.image Subtype.val, ?_, fun R hCR => ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs's hy
  · have key : ∀ y : C, y ∈ Ideal.span (s' : Set C) → (y : E) ∈ spanIn R (s'.image Subtype.val : Set E) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨z, hz, rfl⟩)
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have : ((a • x : C) : E) = (⟨(a : E), hCR a.2⟩ : R) • (x : E) := rfl
        rw [this]; exact Submodule.smul_mem _ _ hx
    show (Submodule.span R jC : Set E) = (Submodule.span R ((s'.image Subtype.val : Finset E) : Set E) : Set E)
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      have hxC : x ∈ C := hj hx
      have hx' : (⟨x, hxC⟩ : C) ∈ Ideal.span (s' : Set C) := by
        show _ ∈ Submodule.span C _
        rw [← hspan]; exact Submodule.subset_span hx
      exact key _ hx'
    · refine Submodule.span_mono fun x hx => ?_
      rw [Finset.coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hs's hy

theorem isEtaleOver_cancel {A B C : Subalgebra k E} (hAB : IsEtaleOver A B) (hAC : IsEtaleOver A C) (hBC : B ≤ C) :
    IsEtaleOver B C := by
  obtain ⟨h1, e1⟩ := hAB
  obtain ⟨h2, e2⟩ := hAC
  letI : Algebra A B := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  letI : Algebra A C := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  letI : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale A B := e1
  haveI : Algebra.Etale A C := e2
  exact ⟨hBC, Algebra.Etale.of_restrictScalars A B C⟩

end Foliation.AllRanks.Global.Stages

end
