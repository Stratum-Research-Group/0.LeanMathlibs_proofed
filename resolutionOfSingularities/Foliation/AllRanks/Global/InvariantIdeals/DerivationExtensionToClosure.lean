import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicLatticeCriterion
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts

section Ext

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

lemma charZero_of_charZero_base (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap k E).injective

lemma derivation_finsetSum_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} (s : Finset ι)
    (f : ι → Derivation R A A) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]

theorem derivation_ext_of_algebraic (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (θ₁ θ₂ : Derivation k E E)
    (h : ∀ a : K, θ₁ (a : E) = θ₂ (a : E)) : θ₁ = θ₂ := by
  haveI : CharZero E := charZero_of_charZero_base k E
  haveI : Algebra.IsSeparable K E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_isSeparable K E
  exact Curves.GaloisCharts.derivation_ext_of_formallyUnramified (S := K) θ₁ θ₂ (fun s => h s)

theorem exists_derivation_extension (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (D : Derivation k K K) :
    ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = ((D a : K) : E) := by
  haveI : CharZero E := charZero_of_charZero_base k E
  haveI : Algebra.IsSeparable K E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  let D' : Derivation k K E := (Algebra.linearMap K E).compDer D
  obtain ⟨θ, hθ⟩ := Curves.GaloisCharts.derivation_extend_of_formallyEtale (S := K) (T := E) D'
  exact ⟨θ, fun a => by simpa [D'] using hθ a⟩

set_option maxHeartbeats 1200000 in
theorem extendedFoliation_le_span_extensions (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) [Module.Finite K F] :
    ∃ θ : Fin (Module.finrank K F) → Derivation k E E, extendedFoliation K F ≤ Submodule.span E (Set.range θ) := by
  classical
  haveI : Module.Free K F := Module.Free.of_divisionRing K F
  let b := Module.finBasis K F
  have hex : ∀ i, ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = (((b i : Derivation k K K) a : K) : E) :=
    fun i => exists_derivation_extension K hK (b i)
  choose θ hθ using hex
  have hle : extendedFoliation K F ≤ Submodule.span E (Set.range θ) := by
    apply Submodule.span_le.2
    rintro η ⟨D, hD, hη⟩
    let c := b.repr ⟨D, hD⟩
    have hDsum : (⟨D, hD⟩ : F) = ∑ i, c i • b i := (b.sum_repr ⟨D, hD⟩).symm
    have heq : η = ∑ i, ((c i : K) : E) • θ i := by
      apply derivation_ext_of_algebraic K hK
      intro a
      rw [hη]
      have : D = ∑ i, c i • (b i : Derivation k K K) := by
        have := congrArg Subtype.val hDsum
        simpa using this
      rw [this, derivation_finsetSum_apply, derivation_finsetSum_apply]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change ((c i * (b i : Derivation k K K) a : K) : E) = (c i : E) * θ i (a : E)
      rw [MulMemClass.coe_mul, hθ]
    rw [heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨θ, hle⟩

theorem finrank_extendedFoliation_le (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) [Module.Finite K F] :
    FiniteDimensional E (extendedFoliation K F) ∧ Module.finrank E (extendedFoliation K F) ≤ Module.finrank K F := by
  obtain ⟨θ, hle⟩ := extendedFoliation_le_span_extensions K hK F
  haveI : FiniteDimensional E (Submodule.span E (Set.range θ)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range θ)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  calc Module.finrank E (extendedFoliation K F) ≤ Module.finrank E (Submodule.span E (Set.range θ)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank K F)) := finrank_range_le_card θ
    _ = Module.finrank K F := Fintype.card_fin _

end Ext

section Omu

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

lemma valuationRingIn_zero (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : (0 : E) ∈ valuationRingIn K' μ :=
  ⟨K'.zero_mem, by
    have : (⟨0, K'.zero_mem⟩ : K') = 0 := rfl
    rw [this, AddValuation.map_zero]
    exact le_top⟩

lemma valuationRingIn_add (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ valuationRingIn K' μ) (hy : y ∈ valuationRingIn K' μ) : x + y ∈ valuationRingIn K' μ := by
  obtain ⟨hx, vx⟩ := hx
  obtain ⟨hy, vy⟩ := hy
  refine ⟨K'.add_mem hx hy, ?_⟩
  have : (⟨x + y, K'.add_mem hx hy⟩ : K') = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this]
  exact le_trans (le_min vx vy) (AddValuation.map_add μ _ _)

lemma valuationRingIn_mul (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x y : E}
    (hx : x ∈ valuationRingIn K' μ) (hy : y ∈ valuationRingIn K' μ) : x * y ∈ valuationRingIn K' μ := by
  obtain ⟨hx, vx⟩ := hx
  obtain ⟨hy, vy⟩ := hy
  refine ⟨K'.mul_mem hx hy, ?_⟩
  have : (⟨x * y, K'.mul_mem hx hy⟩ : K') = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, AddValuation.map_mul]
  exact add_nonneg vx vy

lemma valuationRingIn_sum (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {ι : Type*} (s : Finset ι)
    (g : ι → E) (hg : ∀ i ∈ s, g i ∈ valuationRingIn K' μ) : ∑ i ∈ s, g i ∈ valuationRingIn K' μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuationRingIn_zero K' μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valuationRingIn_add K' μ (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

end Omu

open Statement.CompleteModels

theorem lmu_le_span_of_dual_mem (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    [Module.Finite K F] (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (δ : Fin (Module.finrank K F) → Derivation k E E) (hδ : ∀ i, δ i ∈ extendedFoliation K F ∧ δ i ∈ derivationsPreserving K')
    (hind : LinearIndependent E δ) (hM : ∀ j, DualVectorMemLogFormSpan K' μ δ j) :
    foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ) := by
  classical

  have hspan : extendedFoliation K F ≤ Submodule.span E (Set.range δ) := by
    have hle : Submodule.span E (Set.range δ) ≤ extendedFoliation K F :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hδ i).1)
    have h1 : Module.finrank E (Submodule.span E (Set.range δ)) = Module.finrank K F := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    obtain ⟨hfin, hrk⟩ := finrank_extendedFoliation_le K hK F
    have := Submodule.eq_of_le_of_finrank_le hle (by rw [h1]; exact hrk)
    exact this.symm.le
  intro θ hθ
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (hspan hθ.1)
  have hL := (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hθ.2.1).1 hθ.2
  refine ⟨Module.finrank K F, c, δ, fun j => ?_, fun i => ⟨i, rfl⟩, hc.symm⟩
  obtain ⟨n, c', f, hc', hf, hsum⟩ := hM j
  have hcj : c j = ∑ l, c' l * (θ (f l) / f l) := by
    have : ∀ l, θ (f l) / f l = ∑ i, c i * (δ i (f l) / f l) := by
      intro l
      rw [← hc, derivation_finsetSum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ l, c' l * (c i * (δ i (f l) / f l)) = c i * (if i = j then 1 else 0) := by
      intro i
      rw [← hsum i, Finset.mul_sum]
      congr 1; ext l; ring
    simp [this]
  rw [hcj]
  exact valuationRingIn_sum K' μ _ _ (fun l _ => valuationRingIn_mul K' μ (hc' l) (hL (f l) (hf l).1 (hf l).2))

end Foliation.AllRanks.Global.InvariantIdeals
