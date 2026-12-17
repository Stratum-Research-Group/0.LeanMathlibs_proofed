import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isUnit_iff_valuation_eq_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) (f : R) :
    IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 h
    have e : w (f : Ω) * w (g : Ω) = 1 := by
      rw [← map_mul]; have : (f : Ω) * g = 1 := congrArg Subtype.val hg
      rw [this, map_one]
    refine le_antisymm (h1 _ f.2) ?_
    calc (1 : ℝ≥0) = w (f : Ω) * w (g : Ω) := e.symm
      _ ≤ w (f : Ω) * 1 := by gcongr; exact h1 _ g.2
      _ = _ := mul_one _
  · intro h
    have h0 : (f : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(f : Ω)⁻¹, h2 _ f.2 h⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem isLocalRing_of_valuation_le_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) :
    IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_iff_valuation_eq_one R h1 h2, isUnit_iff_valuation_eq_one R h1 h2]
  rcases lt_or_eq_of_le (h1 _ a.2) with h | h
  · right
    exact Valuation.map_one_sub_of_lt w h
  · exact Or.inl h

theorem mem_maximalIdeal_iff_valuation_lt_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    [IsLocalRing R] (f : R) : f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valuation_eq_one R h1 h2]
  exact ⟨fun h => lt_of_le_of_ne (h1 _ f.2) h, fun h => ne_of_lt h⟩

theorem mem_adjoin_union_iff_mem_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (κ : Subfield Ω) (S : Set Ω) {f : Ω} :
    f ∈ Algebra.adjoin k ((κ : Set Ω) ∪ S) ↔ f ∈ Algebra.adjoin κ S := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (Algebra.adjoin κ S).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin hx
    | algebraMap c => exact (Algebra.adjoin κ S).algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

instance instCharPSubalgebra (R : Subalgebra k Ω) : CharP R p := RingHom.charP (R.val : R →+* Ω) Subtype.val_injective p

theorem ringExpChar_eq : ringExpChar Ω = p := ringExpChar.eq Ω p

theorem frobenius_finite_of_isAffineModel {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κ w K A) :
    (frobenius κ p).Finite := by
  obtain ⟨_, hF⟩ := h.1.2.1
  have e := ringExpChar_eq (Ω := Ω) (p := p)
  convert hF using 2
  exact e.symm

variable {K : IntermediateField k Ω} (C : ValuationChart w K)

theorem isLocalRing_chartRing : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h)

theorem mem_maximalIdeal_chartRing_iff (f : C.R) : letI := isLocalRing_chartRing C; f ∈ IsLocalRing.maximalIdeal C.R ↔ w (f : Ω) < 1 :=
  letI := isLocalRing_chartRing C
  mem_maximalIdeal_iff_valuation_lt_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h) f

theorem isFrobeniusFinite_chartRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : IsFrobeniusFinite p C.R := by
  classical
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  let ι : κ →+* C.R := κ.subtype.codRestrict C.R.toSubring fun c => hBR (hB.ground_subset c c.2)
  letI : Algebra κ C.R := ι.toAlgebra
  have hSR : ∀ s ∈ S, s ∈ C.R := fun s hs => hBR (hS ▸ Algebra.subset_adjoin (Or.inr hs))
  let σ : Finset C.R := S.attach.image fun s => ⟨s.1, hSR s.1 s.2⟩
  have key : ∀ f (hf : f ∈ Algebra.adjoin κ (S : Set Ω)), ∃ g ∈ Algebra.adjoin κ (σ : Set C.R), (g : Ω) = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact ⟨⟨x, hSR x hx⟩, Algebra.subset_adjoin (by
        simp only [σ, Finset.coe_image, Set.mem_image]; exact ⟨⟨x, hx⟩, by simp, rfl⟩), rfl⟩
    | algebraMap c => exact ⟨algebraMap κ C.R c, Subalgebra.algebraMap_mem _ c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a + b, add_mem ha hb, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a * b, mul_mem ha hb, rfl⟩
  have : Algebra.EssFiniteType κ C.R := by
    refine (Algebra.essFiniteType_iff κ C.R).mpr ⟨σ, fun z => ?_⟩
    have hz : (z : Ω) ∈ centerSubalgebra w B := by rw [← hR]; exact z.2
    obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
    rw [hS, mem_adjoin_union_iff_mem_adjoin hk] at hg hh
    obtain ⟨g', hg', rfl⟩ := key g hg
    obtain ⟨h', hh', rfl⟩ := key h hh
    have h0 : (h' : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    refine ⟨h', hh', (isUnit_iff_valuation_eq_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h) h').2 hh1, ?_⟩
    have : z * h' = g' := Subtype.ext (by show (z : Ω) * h' = g'; rw [hz', div_mul_cancel₀ _ h0])
    rw [this]; exact hg'
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType κ C.R (frobenius_finite_of_isAffineModel hB)

def coordInRing (i : C.CoordinateIndex) : C.R := ⟨C.coords i, C.coords_mem i⟩

def paramInRing (j : Fin (C.r + C.c)) : C.R := ⟨C.params (finSumFinEquiv.symm j), (C.params_mem_and_valuation_lt_one _).1⟩

def paramToIdx : Fin C.r ⊕ Fin C.c → C.CoordinateIndex := Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))

theorem paramToIdx_injective : Function.Injective (paramToIdx C) := by
  rintro (a | a) (b | b) h <;> simp [paramToIdx] at h ⊢ <;> exact h

theorem params_eq_coords_paramToIdx (j : Fin C.r ⊕ Fin C.c) : C.params j = C.coords (paramToIdx C j) := by rcases j with a | a <;> rfl

theorem span_paramInRing : letI := isLocalRing_chartRing C; Ideal.span (Set.range (paramInRing C)) = IsLocalRing.maximalIdeal C.R := by
  letI := isLocalRing_chartRing C
  have hz : ∀ i, C.params i ∈ C.R := fun i => (C.params_mem_and_valuation_lt_one i).1
  have hr : Set.range (paramInRing C) = Set.range fun i => (⟨C.params i, hz i⟩ : C.R) :=
    (finSumFinEquiv.symm.surjective.range_comp fun i => (⟨C.params i, hz i⟩ : C.R))
  rw [hr]
  ext f
  rw [mem_maximalIdeal_chartRing_iff]
  exact ⟨fun h => ((memIdealSpan_iff_mem_span hz f).2 h).valuation_lt_one (fun _ hf => C.valuation_le_one hf) fun i => (C.params_mem_and_valuation_lt_one i).2,
    fun h => (memIdealSpan_iff_mem_span hz f).1 (C.memIdealSpan_params f.2 h)⟩

theorem coe_sum_pMonomial_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → C.R) (a : (ι → Fin p) → C.R) :
    ((∑ I, pMonomial p t I * a I ^ p : C.R) : Ω) = ∑ I, pMonomial p (fun i => (t i : Ω)) I * (a I : Ω) ^ p := by
  simp [pMonomial]

theorem exists_pMonomial_expansion_coordInRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (f : C.R) :
    ∃ a : (C.CoordinateIndex → Fin p) → C.R, f = ∑ I, pMonomial p (coordInRing C) I * a I ^ p := by
  letI := isLocalRing_chartRing C
  let W : Fin C.s → C.R := fun l => ⟨C.W l, C.W_mem l⟩
  have hRS : ResiduePIndependence.IsResiduePSpanning p W := by
    intro f
    have h := C.res_pb f f.2
    rw [ringExpChar_eq (Ω := Ω) (p := p)] at h
    obtain ⟨g, hg, h⟩ := h
    refine ⟨fun I => ⟨g I, hg I⟩, ?_⟩
    rw [mem_maximalIdeal_chartRing_iff, Subalgebra.coe_sub, coe_sum_pMonomial_mul_pow]
    exact h
  have hsp := ResiduePIndependence.exists_eq_sum_pMonomial_of_sub_mem_span_pow (isFrobeniusFinite_chartRing C hk) (Sum.elim (paramInRing C) W) (paramInRing C)
    (fun j => span_paramInRing C ▸ Ideal.subset_span ⟨j, rfl⟩) (ResiduePIndependence.exists_sub_sum_pMonomial_sum_elim_mem_span_pow _ C.R (paramInRing C) (span_paramInRing C) W hRS)
  let e : C.CoordinateIndex ≃ Fin (C.r + C.c) ⊕ Fin C.s :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  have he : coordInRing C = Sum.elim (paramInRing C) W ∘ e := by
    funext i
    rcases i with i | i | i <;> apply Subtype.ext <;> simp [e, coordInRing, paramInRing, W, ValuationChart.coords, ValuationChart.params]
  have hsp0 : ∀ f : C.R, ∃ a : (Fin (C.r + C.c) ⊕ Fin C.s → Fin p) → C.R,
      f - ∑ I, pMonomial p (Sum.elim (paramInRing C) W) I * a I ^ p ∈ (⊥ : Ideal C.R) := fun f => by
    obtain ⟨a, ha⟩ := hsp f
    exact ⟨a, by rw [← ha, sub_self]; exact zero_mem _⟩
  obtain ⟨a, ha⟩ := ResiduePIndependence.exists_sub_sum_pMonomial_comp_equiv_mem e hsp0 f
  exact ⟨a, by rw [he]; exact sub_eq_zero.mp ((Submodule.mem_bot _).mp ha)⟩

theorem existsUnique_pMonomial_expansion_of_mem (f : Ω) (hf : f ∈ K) : ∃! a : (C.CoordinateIndex → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p C.coords I * a I ^ p := by
  have h := C.pb f hf
  rw [ringExpChar_eq (Ω := Ω) (p := p)] at h
  exact h

def coordInField (i : C.CoordinateIndex) : K := ⟨C.coords i, C.mem_of_mem_centerRing (C.coords_mem i)⟩

theorem isPBasis_coordInField : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInField C) := by
  have hc : ∀ a : (C.CoordinateIndex → Fin p) → K, ((∑ I, pMonomial p (coordInField C) I * a I ^ p : K) : Ω) =
      ∑ I, pMonomial p C.coords I * (a I : Ω) ^ p := fun a => by simp [pMonomial, coordInField]
  intro f
  obtain ⟨a, ⟨ha, hf⟩, hu⟩ := existsUnique_pMonomial_expansion_of_mem (p := p) C f f.2
  refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext (by rw [hc]; exact hf), fun b hb => ?_⟩
  have := hu (fun I => (b I : Ω)) ⟨fun I => (b I).2, by rw [← hc, ← hb]⟩
  funext I; exact Subtype.ext (congrFun this I)

theorem isPBasis_coordInRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInRing C) := by
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun a ha I => ?_) (exists_pMonomial_expansion_coordInRing C hk)
  have h0 : (0 : Ω) = ∑ I, pMonomial p C.coords I * (a I : Ω) ^ p := by
    have := congrArg Subtype.val ha
    rw [coe_sum_pMonomial_mul_pow] at this; exact this.symm
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := (existsUnique_pMonomial_expansion_of_mem (p := p) C 0 K.zero_mem).unique (y₁ := fun I => (a I : Ω)) (y₂ := fun _ => 0)
    ⟨fun I => C.mem_of_mem_centerRing (a I).2, h0⟩ ⟨fun _ => K.zero_mem, by simp [zero_pow hp0]⟩
  exact Subtype.ext (congrFun this I)

theorem pSpansWithin_chartRing_coords (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : PSpansWithin p (C.R : Set Ω) C.coords := fun f hf => by
  obtain ⟨a, ha⟩ := exists_pMonomial_expansion_coordInRing (p := p) C hk ⟨f, hf⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg Subtype.val ha
  rwa [coe_sum_pMonomial_mul_pow] at this

def finIdxEquiv : Fin (C.r + C.c + C.s) ≃ C.CoordinateIndex :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] [CharP R p] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') {t : ι' → R} (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (t ∘ e) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hi : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t := fun a ha I =>
    congrFun ((ht 0).unique (y₁ := a) (y₂ := fun _ => 0) ha.symm (by simp [zero_pow hp0])) I
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (ResiduePIndependence.isPIndependent_comp_equiv e hi) fun f => ?_
  obtain ⟨a, ha⟩ := ResiduePIndependence.exists_sub_sum_pMonomial_comp_equiv_mem (J := (⊥ : Ideal R)) e (fun f => by
    obtain ⟨a, ha, -⟩ := ht f
    exact ⟨a, by rw [← ha, sub_self]; exact zero_mem _⟩) f
  exact ⟨a, sub_eq_zero.mp ((Submodule.mem_bot _).mp ha)⟩
end

theorem chartCoordsSpanPBasis_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartCoordsSpanPBasis k Ω w := by
  intro K C
  unfold HasPDegree
  rw [ringExpChar_eq (Ω := Ω) (p := p)]
  exact ⟨pSpansWithin_chartRing_coords C hk, coordInField C ∘ finIdxEquiv C, isPBasis_comp_equiv _ (isPBasis_coordInField C)⟩

theorem isThickPBasisRing_comap_chartRing {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {K : IntermediateField k Ω} (C : ValuationChart w K)
    (hT : IsThick w K) : IsThickPBasisRing p (Desingularization.restrict w K) (C.R.toSubring.comap (K.val : K →+* Ω)) (coordInField C ∘ finIdxEquiv C) := by
  unfold IsThick at hT
  rw [ringExpChar_eq (Ω := Ω) (p := p)] at hT
  refine ⟨hT, isPBasis_comp_equiv _ (isPBasis_coordInField C), fun f hf => ?_, fun i => C.coords_mem _, fun f hf => C.valuation_le_one hf, ?_⟩
  · obtain ⟨a, ha⟩ := ((isPBasis_comp_equiv (finIdxEquiv C) (isPBasis_coordInRing (p := p) C hk)) ⟨f, hf⟩).exists
    refine ⟨fun I => ⟨a I, C.mem_of_mem_centerRing (a I).2⟩, fun I => (a I).2, Subtype.ext ?_⟩
    have := congrArg Subtype.val ha
    rw [coe_sum_pMonomial_mul_pow] at this
    simpa [pMonomial, coordInField, coordInRing] using this
  · have := C.isNoetherianRing_centerRing hk
    let φ : C.R →+* (C.R.toSubring.comap (K.val : K →+* Ω)) :=
      { toFun := fun f => ⟨⟨f, C.mem_of_mem_centerRing f.2⟩, f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl }
    exact isNoetherianRing_of_surjective _ _ φ fun g => ⟨⟨g.1, g.2⟩, rfl⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
