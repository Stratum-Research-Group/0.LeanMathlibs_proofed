import Foliation.Curves.Local.Derivations.HenselisationMonomialDetection
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

namespace Foliation.Curves.Local.Derivations

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

def BlockTower.nil (Ω : Type u) : BlockTower Ω where
  numBlocks := 0
  blockLen := fun j => j.elim0
  generator := fun j => j.elim0

theorem BlockTower.nil_isTower (F : MonomialFrame K) : (nil Ω).IsBlockTower F := fun j => j.elim0

def BaseChart.toChart (b : BaseChart F) : TowerChart F (BlockTower.nil Ω) where
  toBaseChart := b
  center := fun _ => 0
  radius := fun _ => 0

theorem BaseChart.toChart_isChart {b : BaseChart F} (hb : b.IsBaseChart) : b.toChart.IsTowerChart :=
  ⟨hb, fun j => j.elim0, fun p => p.1.elim0, fun p => p.1.elim0⟩

theorem BaseChart.toChart_baseRing (b : BaseChart F) : b.toChart.stageRing 0 = b.baseRing := rfl

theorem nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure (b : BaseChart F) (hb : b.IsBaseChart) {γ : ℝ}
    (hγ : γ ∈ AddSubmonoid.closure (Set.range b.exponent)) : 0 ≤ γ ∧ γ ∈ divisibleValueGroup K := by
  induction hγ using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨(hb.exponent_pos i).le, hb.exponent_mem i⟩
  | zero => exact ⟨le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨add_nonneg hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩

variable [IsUltrametricDist Ω]

theorem xpow_mem_baseRing_of_mem_exponent_closure (hF : F.IsMonomialFrame) (b : BaseChart F) (hb : b.IsBaseChart) {γ : ℝ}
    (hγ : γ ∈ AddSubmonoid.closure (Set.range b.exponent)) : F.valuePow γ ∈ b.baseRing := by
  induction hγ using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩)
  | zero => rw [xpow_zero hF]; exact Subalgebra.one_mem _
  | add x y hx' hy' hx hy =>
    rw [hF.valuePow_add _ (nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure b hb hx').2 _ (nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure b hb hy').2]
    exact Subalgebra.mul_mem _ hx hy

theorem norm_xpow_lt_one_iff_pos (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ‖F.valuePow γ‖ < 1 ↔ 0 < γ := by
  have hne := hF.valuePow_ne_zero _ hγ
  have hv := hF.addValReal_valuePow _ hγ
  unfold addValReal at hv
  have h0 : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 hne
  rw [← Real.log_neg_iff h0]
  constructor <;> intro h <;> linarith

end

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem baseMonomialMembership (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F)
    (hL7 : ChartRingsRegularHenselisation K F) : BaseMonomialMembership K F := by
  haveI := h.1.2.1
  have hF := h.2
  intro b hb γ hγ
  have hmem : F.valuePow γ ∈ b.baseRing ↔ γ ∈ AddSubmonoid.closure (Set.range b.exponent) := by
    refine ⟨fun hz => ?_, xpow_mem_baseRing_of_mem_exponent_closure hF b hb⟩
    have hκ1 : ∀ c ∈ b.residueField, c ≠ 0 → ‖c‖ = 1 := fun c hc hc0 => hL1.1 c (hb.residueField_le hc) hc0
    have hH := ((hL7 (BlockTower.nil Ω) (BlockTower.nil_isTower F) b.toChart (BaseChart.toChart_isChart hb)).2 0
      le_rfl).2.2.1
    have hxind := algebraicIndependent_xp h hL1 b hb
    have hind : AlgebraicIndependent b.residueField (Sum.elim b.monomial (PEmpty.elim : PEmpty → Ω)) := by
      have := hxind.comp (Equiv.sumEmpty (Fin F.valueRank) PEmpty) (Equiv.injective _)
      convert this using 1
      funext i
      cases i with
      | inl i => simp
      | inr i => exact i.elim
    exact exponent_mem_closure_of_xpow_mem_henselisation hF b hb hκ1 (PEmpty.elim : PEmpty → Ω) (fun i => i.elim) hind _
      (by ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, IsEmpty.exists_iff, iff_false];
          rintro ⟨p, _, _⟩; exact p.1.elim0) b.baseRing hH hγ hz
  refine ⟨hmem, ?_⟩
  rw [normLtOneInSubalgebra, Set.mem_ofPred_eq, hmem, norm_xpow_lt_one_iff_pos hF hγ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.ne'⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne (nonneg_and_mem_divisibleValueGroup_of_mem_exponent_closure b hb h1).1 h2.symm⟩

end

end Foliation.Curves.Local.Derivations
