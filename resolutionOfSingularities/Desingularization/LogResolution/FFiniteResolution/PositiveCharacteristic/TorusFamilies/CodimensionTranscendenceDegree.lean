import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TranscendenceDegreeOfPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_forall₂_of_forall_exists {α β : Type*} (P : α → β → Prop) :
    ∀ L : List α, (∀ a ∈ L, ∃ b, P a b) → ∃ L' : List β, List.Forall₂ P L L'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨L', hL'⟩ := exists_forall₂_of_forall_exists P L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: L', List.Forall₂.cons hb hL'⟩

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem exists_isPresentationWordAt {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ l, c.IsPresentationWordAt R l := by
  obtain ⟨l', hl'⟩ := exists_forall₂_of_forall_exists (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M (by
    intro m _
    obtain ⟨i, hi⟩ := m.cover R hR
    exact ⟨m.p i, i, rfl, R, hi, dominates_refl R⟩)
  exact ⟨c.tor :: l', l', rfl, hl'⟩

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem gauss_C_of_toFun_eq_one {σ : Type} (w : SeminormPoint k K) (x : K) (hx : w.v x = 1) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C x : MvPowerSeries σ K) = 1 := by
  classical
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  have hle : ∀ d, w.v (coeff d (C x : MvPowerSeries σ K)) ≤ 1 := by
    intro d
    rw [coeff_C]
    split_ifs
    · exact hx.le
    · rw [toFun_zero]; exact zero_le_one
  apply le_antisymm
  · exact ciSup_le hle
  · have hb : BddAbove (Set.range fun d => w.v (coeff d (C x : MvPowerSeries σ K))) :=
      ⟨1, by rintro _ ⟨d, rfl⟩; exact hle d⟩
    refine le_ciSup_of_le hb 0 ?_
    rw [coeff_C, if_pos rfl, hx]

theorem lcIndep_zero {σ : Type} (w : SeminormPoint k K) (F G : Fin 0 → MvPowerSeries σ K) : LeadingCoeffsAlgIndependent w F G := by
  intro D q _ hα _
  obtain ⟨α, hα⟩ := hα
  have hα0 : α = 0 := Subsingleton.elim _ _
  subst hα0
  have hsum : (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) =
      (C (q.coeff 0) : MvPowerSeries σ K) := by
    rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
    · simp
    · intro b _ hb; exact absurd (Subsingleton.elim b 0) hb
    · intro h0
      rw [MvPolynomial.notMem_support_iff.mp h0]; simp
  rw [hsum]
  exact gauss_C_of_toFun_eq_one w _ hα

theorem locAt_bot_eq_top {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) : localizationAt A ⊥ = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  unfold localizationAt
  have h1 : a ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ (⊥ : Ideal A) ∧ x = (b : K)⁻¹}) :=
    Algebra.subset_adjoin (Or.inl ha)
  have h2 : b⁻¹ ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ (⊥ : Ideal A) ∧ x = (b : K)⁻¹}) := by
    apply Algebra.subset_adjoin
    refine Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩
    rw [Ideal.mem_bot]
    intro h; apply hb0; exact congrArg Subtype.val h
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ h1 h2

theorem top_mem_space {j} (F : TorusVarietyWithBoundary k K j) : (⊤ : Subalgebra k K) ∈ F.X := by
  obtain ⟨⟨s, _, ⟨A, hAs⟩, hch, hX⟩, _⟩ := F.var
  rw [hX]
  refine Set.mem_iUnion₂.mpr ⟨A, hAs, ⊥, Ideal.isPrime_bot, (locAt_bot_eq_top (hch A hAs)).symm⟩

theorem trdeg_eq (hResidueGradingTrdeg : ResidueGradingTrdeg k) {j} (F : TorusVarietyWithBoundary k K j) (hfin : ∃ N : ℕ, Algebra.trdeg k K = N) :
    Algebra.trdeg k K = ((F.G.effectiveDimension.toNat + F.G.rank : ℕ) : Cardinal) := by
  obtain ⟨_, h⟩ := hResidueGradingTrdeg K K j F F.G ⊤ (Subalgebra.topEquiv : (⊤ : Subalgebra k K) ≃ₐ[k] K).toAlgHom
    (top_mem_space F) Subalgebra.topEquiv.surjective (fun l x hx => ⟨⟨x, Algebra.mem_top⟩, hx, rfl⟩)
  obtain ⟨N, hN⟩ := hfin
  have hlt : F.G.effectiveDimension < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans (h.symm.trans hN).le) (Cardinal.natCast_lt_aleph0 (n := N))
  rw [h, Nat.cast_add, Cardinal.cast_toNat_of_lt_aleph0 hlt]

theorem exists_trdeg_eq_natCast {j} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (_hR : R ∈ F.X) (_h1 : (1 : K) ∈ F.π R) :
    ∃ N : ℕ, Algebra.trdeg k K = N := by
  obtain ⟨⟨s, _, ⟨A, hAs⟩, hch, _⟩, _⟩ := F.var
  have : Algebra.EssFiniteType k K := Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra (hch A hAs).1 (hch A hAs).2.1
  exact Desingularization.LogResolution.FFiniteRings.PDegree.exists_trdeg_eq_natCast

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TranscendenceDegreeOfPresentations
