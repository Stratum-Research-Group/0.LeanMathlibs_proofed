import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K) ≠ 0 := by
  intro h0
  apply hb
  have : b = 0 := Subtype.ext h0
  rw [this]
  exact q.zero_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff (A : Subalgebra k K) (q : Ideal A) [hq : q.IsPrime] (x : K) :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = (a : K) / (b : K) := by
  constructor
  · intro hx
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt at hx
    refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_) (fun y w _ _ hy hw => ?_)
      (fun y w _ _ hy hw => ?_) hx
    · rcases hy with hy | ⟨b, hb, rfl⟩
      · exact ⟨⟨y, hy⟩, 1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    · exact ⟨algebraMap k A r, 1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simp⟩
    · obtain ⟨a, b, hb, rfl⟩ := hy
      obtain ⟨c, d, hd, rfl⟩ := hw
      refine ⟨a * d + c * b, b * d, fun h => (hq.mem_or_mem h).elim hb hd, ?_⟩
      rw [div_add_div _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hd)]
      push_cast
      ring
    · obtain ⟨a, b, hb, rfl⟩ := hy
      obtain ⟨c, d, hd, rfl⟩ := hw
      refine ⟨a * c, b * d, fun h => (hq.mem_or_mem h).elim hb hd, ?_⟩
      rw [div_mul_div_comm]
      push_cast
      rfl
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff (A : Subalgebra k K) (q : Ideal A) [hq : q.IsPrime] (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) (a : K) ↔ a ∉ q := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ haq
    obtain ⟨c, d, hd, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff A q _).1 hinv
    have hd0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hd
    have : (d : K) = (a : K) * (c : K) := by
      field_simp at he
      linear_combination he
    have hdac : d = a * c := Subtype.ext (by rw [this]; rfl)
    exact hd (hdac ▸ q.mul_mem_right c haq)
  · intro ha
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem ha,
      Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.exists_mul_mem_of_forall_exists {S : Type u} [CommRing S] [IsNoetherianRing S] (I J z : Ideal S) [hz : z.IsPrime]
    (hI : ∀ y ∈ I, ∃ m, m ∉ z ∧ m * y ∈ J) : ∃ h, h ∉ z ∧ ∀ y ∈ I, h * y ∈ J := by
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  classical
  let m : S → S := fun y => if hy : y ∈ I then Classical.choose (hI y hy) else 1
  have hm : ∀ y ∈ I, m y ∉ z ∧ m y * y ∈ J := fun y hy => by
    simp only [m, dif_pos hy]
    exact Classical.choose_spec (hI y hy)
  have hsI : ∀ y ∈ s, y ∈ I := fun y hy => hs ▸ Submodule.subset_span hy
  refine ⟨∏ y ∈ s, m y, fun h => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := (hz.prod_mem_iff).1 h
    exact (hm y (hsI y hy)).1 hyz
  · rw [← hs] at hy
    refine Submodule.span_induction (fun x hx => ?_) ?_ (fun x w _ _ hx hw => ?_)
      (fun c x _ hx => ?_) hy
    · rw [← Finset.mul_prod_erase s m hx, mul_comm (m x), mul_assoc]
      exact J.mul_mem_left _ (hm x (hsI x hx)).2
    · rw [mul_zero]
      exact J.zero_mem
    · rw [mul_add]
      exact J.add_mem hx hw
    · rw [smul_eq_mul, mul_left_comm]
      exact J.mul_mem_left c hx

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
