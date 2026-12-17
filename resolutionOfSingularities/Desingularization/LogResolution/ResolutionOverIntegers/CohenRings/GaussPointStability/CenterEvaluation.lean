import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveNearCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessRebasing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ChartFreeNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace EvaluationOnCenter
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

theorem isDistinguished_definingEquation_of_isLift {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) : IsDistinguished V (j (C.definingEquation p)) := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.exists_monomial_eq_teichmuller_mul hL
  have e : j (C.definingEquation p) = (p : WittVector p O) -
      WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.monomialValue C τ₀) * (W * j C.g) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast, hW, mul_assoc]
  rw [e]; exact isDistinguishedSubTeichmuller V _ _ hL.2.2

theorem span_eq_of_isDistinguished_of_mem_span {ξ x : WittVector p O} (hξ : IsDistinguished V ξ) (hx : IsDistinguished V x) (hm : x ∈ Ideal.span {ξ}) :
    Ideal.span {ξ} = Ideal.span {x} := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hm
  have hu : IsUnit z := isUnitOfDistinguishedDvd V ξ x z hξ hx (by rw [← hz, mul_comm])
  rw [← hz, mul_comm, Ideal.span_singleton_mul_right_unit hu]

theorem algebraMap_untiltRing_injective (ξ : WittVector p O) : Function.Injective (algebraMap (UntiltRing V ξ) (UntiltField V ξ)) :=
  IsFractionRing.injective (UntiltRing V ξ) (UntiltField V ξ)

theorem isChartFreeNear_comp {Aa Rr : Type u} [CommRing Aa] [CommRing Rr] (f : Aa →+* Rr) {πA : Ideal Aa} {πR : Ideal Rr}
    (hπ : ∀ x ∈ πA, f x ∈ πR) {ξP ξQ : WittVector p O} {ηP : Rr →+* UntiltRing V ξP} {ηQ : Rr →+* UntiltRing V ξQ}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsChartFreeNear V πR ξP ηP ξQ ηQ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsChartFreeNear V πA ξP (ηP.comp f) ξQ (ηQ.comp f) := by
  obtain ⟨ϖ, hϖ, h1, h2, h3⟩ := h
  exact ⟨ϖ, hϖ, fun x hx => h1 _ (hπ x hx), fun x hx => h2 _ (hπ x hx), fun a => h3 (f a)⟩

end
end EvaluationOnCenter

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EvaluationOnCenter

theorem le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (hR : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

namespace EvaluationOnCenter
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

noncomputable def liftOfInjective {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C)
    (hf : Function.Injective f) (g : A →+* C) (h : ∀ a, ∃ b, f b = g a) : A →+* B where
  toFun a := Classical.choose (h a)
  map_one' := hf (by rw [Classical.choose_spec (h 1), map_one, map_one])
  map_mul' a b := hf (by
    rw [Classical.choose_spec (h (a * b)), map_mul, map_mul, Classical.choose_spec (h a), Classical.choose_spec (h b)])
  map_zero' := hf (by rw [Classical.choose_spec (h 0), map_zero, map_zero])
  map_add' a b := hf (by
    rw [Classical.choose_spec (h (a + b)), map_add, map_add, Classical.choose_spec (h a), Classical.choose_spec (h b)])

theorem apply_liftOfInjective {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C)
    (hf : Function.Injective f) (g : A →+* C) (h : ∀ a, ∃ b, f b = g a) (a : A) :
    f (liftOfInjective f hf g h a) = g a := Classical.choose_spec (h a)

noncomputable def constantCoeffReduction (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (ϖ : O)
    (h : WittVector.constantCoeff ξ ∈ Ideal.span {ϖ}) : UntiltRing V ξ →+* O ⧸ Ideal.span {ϖ} :=
  Ideal.Quotient.lift (Ideal.span {ξ}) ((Ideal.Quotient.mk (Ideal.span {ϖ})).comp WittVector.constantCoeff) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ h)

theorem constantCoeffReduction_mk (ξ : WittVector p O) (ϖ : O) (h : WittVector.constantCoeff ξ ∈ Ideal.span {ϖ}) (w : WittVector p O) :
    constantCoeffReduction V ξ ϖ h (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk _ (WittVector.constantCoeff w) := rfl

theorem v_constantCoeff_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  exact ha

theorem mem_span_singleton_of_v_le {x ϖ : O} (h : V.v x ≤ V.v ϖ) : x ∈ Ideal.span {ϖ} :=
  Ideal.mem_span_singleton.mpr (V.dvd_of_le x ϖ h)

theorem exists_mem_span_teichmuller_of_untiltNorm_lt_one {ξ y : WittVector p O} (h : untiltNorm V ξ y < 1) :
    ∃ c : O, V.v c < 1 ∧ y ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
  unfold untiltNorm at h
  have hne : ((fun c => V.v c) '' {c : O | y ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}).Nonempty := by
    refine ⟨V.v 1, 1, ?_, rfl⟩
    show y ∈ Ideal.span _
    rw [map_one, Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq]
    trivial
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨c, hlt, hc⟩

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → k}

theorem seminorm_eq_untiltFieldNorm_eval (P : UntiltPoint V k K' t) {x : K'} (h : x ∈ P.R) : P.seminorm x = untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) := by
  unfold UntiltPoint.seminorm; rw [dif_pos h]

theorem seminorm_nonneg (P : UntiltPoint V k K' t) (x : K') : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem seminorm_add_le_max (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  rw [seminorm_eq_untiltFieldNorm_eval P (P.R.add_mem hx hy), seminorm_eq_untiltFieldNorm_eval P hx, seminorm_eq_untiltFieldNorm_eval P hy]
  have e : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add]
  have := (hCy P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  exact_mod_cast this

theorem seminorm_mul (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) {x y : K'} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  rw [seminorm_eq_untiltFieldNorm_eval P (P.R.mul_mem hx hy), seminorm_eq_untiltFieldNorm_eval P hx, seminorm_eq_untiltFieldNorm_eval P hy]
  have e : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem untiltFieldNorm_eval_le_one_of_isCenter {P : UntiltPoint V k K' t} {R : Subalgebra k K'} (hc : IsCenter P R) (x : R) :
    untiltFieldNorm V P.ξ (P.η (Subalgebra.inclusion hc.1 x)) ≤ 1 := by
  have h := (hc.2 x x.2).1
  rw [seminorm_eq_untiltFieldNorm_eval P (hc.1 x.2)] at h
  exact_mod_cast h

noncomputable def evalOnCenter (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) (R : Subalgebra k K') (hc : IsCenter P R) :
    R →+* UntiltRing V P.ξ :=
  liftOfInjective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) (algebraMap_untiltRing_injective P.ξ) (P.η.comp (Subalgebra.inclusion hc.1).toRingHom)
    (fun x => ((hCy P.ξ P.dist).2.2.2.2.2.2 _).mp (untiltFieldNorm_eval_le_one_of_isCenter hc x))

theorem algebraMap_evalOnCenter (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K' t) (R : Subalgebra k K') (hc : IsCenter P R) (x : R)
    (h : (x : K') ∈ P.R) : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (evalOnCenter hCy P R hc x) = P.η ⟨x, h⟩ := by
  unfold evalOnCenter; rw [apply_liftOfInjective]; rfl

end
end EvaluationOnCenter

namespace EvaluationOnCenter
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx0
  have hx' : x ∈ Submodule.span R S := hx0
  clear hx0
  induction hx' using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem boundaryIdeal_subset_of_mem_space {j : ℕ} (F : EquivariantBoundaryVariety k K j) {R₀ : Subalgebra k K} (h : R₀ ∈ F.X) : F.π R₀ ⊆ R₀ := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := F.var
  have h' := h
  rw [hX] at h'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp h'
  have hsub : spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem hAs
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hch A hAs) hsub
  rw [hS R₀ hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → k}

theorem isCenter_of_dominates {P : UntiltPoint V k K t} {R R₀ : Subalgebra k K} (hc : IsCenter P R) (hdom : Dominates R R₀) :
    IsCenter P R₀ := by
  refine ⟨le_trans hdom.1 hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact (hc.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2

theorem seminorm_le_untiltIdealNorm_of_mem_boundaryIdeal {j : ℕ} (F : EquivariantBoundaryVariety k K j) {P : UntiltPoint V k K t} {R₀ : Subalgebra k K} (h : R₀ ∈ F.X)
    (hc : IsCenter P R₀) {f : K} (hf : f ∈ F.π R₀) : P.seminorm f ≤ untiltIdealNorm F.X F.π P := by
  unfold untiltIdealNorm
  refine le_csSup ⟨1, ?_⟩ ⟨R₀, h, hc, f, hf, rfl⟩
  rintro r ⟨R₁, h₁, hc₁, g, hg, rfl⟩
  exact (hc₁.2 g (boundaryIdeal_subset_of_mem_space F h₁ hg)).1

theorem untiltIdealNorm_nonneg {j : ℕ} (F : EquivariantBoundaryVariety k K j) (P : UntiltPoint V k K t) : 0 ≤ untiltIdealNorm F.X F.π P := by
  unfold untiltIdealNorm
  apply Real.sSup_nonneg
  rintro r ⟨R₁, -, -, g, -, rfl⟩
  exact seminorm_nonneg P g

theorem mem_and_seminorm_le_of_mem_pullback (hCy : UntiltFieldIsValued V) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {P : UntiltPoint V k K t} {R : Subalgebra k K}
    (hc : IsCenter P R) {x : K} (hx : x ∈ pullback F.X F.π R) : x ∈ R ∧ P.seminorm x ≤ untiltIdealNorm F.X F.π P := by
  have hx' : x ∈ Submodule.span R {f | ∃ R₀ ∈ F.X, Dominates R R₀ ∧ f ∈ F.π R₀} := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem f h =>
    obtain ⟨R₀, h₀, hdom, hf⟩ := h
    exact ⟨hdom.1 (boundaryIdeal_subset_of_mem_space F h₀ hf), seminorm_le_untiltIdealNorm_of_mem_boundaryIdeal F h₀ (isCenter_of_dominates hc hdom) hf⟩
  | zero =>
    refine ⟨R.zero_mem, ?_⟩
    rw [seminorm_eq_untiltFieldNorm_eval P P.R.zero_mem]
    have : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
    rw [this, map_zero, (hCy P.ξ P.dist).2.2.2.2.1 0 |>.mpr rfl]
    exact untiltIdealNorm_nonneg F P
  | add x y _ _ hx hy =>
    refine ⟨R.add_mem hx.1 hy.1, (seminorm_add_le_max hCy P (hc.1 hx.1) (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [seminorm_mul hCy P (hc.1 a.2) (hc.1 hx.1)]
    have h1 := (hc.2 a a.2).1
    have h0 := seminorm_nonneg P x
    calc P.seminorm (a : K) * P.seminorm x ≤ 1 * P.seminorm x := mul_le_mul_of_nonneg_right h1 h0
      _ = P.seminorm x := one_mul _
      _ ≤ _ := hx.2

theorem seminorm_le_untiltIdealNorm_of_mem_span_pullback (hCy : UntiltFieldIsValued V) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {P : UntiltPoint V k K t} {R : Subalgebra k K}
    (hc : IsCenter P R) {x : R} (hx : x ∈ Ideal.span {x : R | (x : K) ∈ pullback F.X F.π R}) :
    P.seminorm x ≤ untiltIdealNorm F.X F.π P := by
  induction hx using Submodule.span_induction with
  | mem f h => exact (mem_and_seminorm_le_of_mem_pullback hCy F hc h).2
  | zero =>
    rw [show ((0 : R) : K) = 0 from rfl, seminorm_eq_untiltFieldNorm_eval P P.R.zero_mem]
    have : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
    rw [this, map_zero, (hCy P.ξ P.dist).2.2.2.2.1 0 |>.mpr rfl]
    exact untiltIdealNorm_nonneg F P
  | add x y _ _ hx hy =>
    exact (seminorm_add_le_max hCy P (hc.1 x.2) (hc.1 y.2)).trans (max_le hx hy)
  | smul a x _ hx =>
    show P.seminorm ((a : K) * (x : K)) ≤ _
    rw [seminorm_mul hCy P (hc.1 a.2) (hc.1 x.2)]
    have h1 := (hc.2 a a.2).1
    nlinarith [seminorm_nonneg P (a : K), seminorm_nonneg P (x : K), untiltIdealNorm_nonneg F P]

theorem localizationAt_ringHom_ext {A : Subalgebra k K} {q : Ideal A} {s₀ : Set K} (hA : Algebra.adjoin k s₀ = A) {T : Type u}
    [CommRing T] (φ₁ φ₂ : localizationAt A q →+* T) (hk : ∀ c : k, φ₁ (algebraMap k _ c) = φ₂ (algebraMap k _ c))
    (hs : ∀ f (h : f ∈ localizationAt A q), f ∈ s₀ → φ₁ ⟨f, h⟩ = φ₂ ⟨f, h⟩) (x : localizationAt A q) : φ₁ x = φ₂ x := by
  have hAL : A ≤ localizationAt A q := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hEqOnA : ∀ y, y ∈ A → ∀ h : y ∈ localizationAt A q, φ₁ ⟨y, h⟩ = φ₂ ⟨y, h⟩ := by
    intro y hy
    rw [← hA] at hy
    induction hy using Algebra.adjoin_induction with
    | mem y h => exact fun h' => hs y h' h
    | algebraMap c => exact fun _ => hk c
    | add y z hy hz ihy ihz =>
      intro h
      have hy' : y ∈ localizationAt A q := hAL (hA ▸ hy)
      have hz' : z ∈ localizationAt A q := hAL (hA ▸ hz)
      have e : (⟨y + z, h⟩ : localizationAt A q) = ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
      rw [e, map_add, map_add, ihy hy', ihz hz']
    | mul y z hy hz ihy ihz =>
      intro h
      have hy' : y ∈ localizationAt A q := hAL (hA ▸ hy)
      have hz' : z ∈ localizationAt A q := hAL (hA ▸ hz)
      have e : (⟨y * z, h⟩ : localizationAt A q) = ⟨y, hy'⟩ * ⟨z, hz'⟩ := rfl
      rw [e, map_mul, map_mul, ihy hy', ihz hz']
  obtain ⟨x, hx⟩ := x
  suffices H : ∀ y (hy : y ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ q ∧ x = (b : K)⁻¹})),
      φ₁ ⟨y, hy⟩ = φ₂ ⟨y, hy⟩ from H x hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y h =>
    rcases h with h | ⟨b, hb, rfl⟩
    · exact hEqOnA y h _
    · have hx : (b : K)⁻¹ ∈ localizationAt A q := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      show φ₁ ⟨(b : K)⁻¹, hx⟩ = φ₂ ⟨(b : K)⁻¹, hx⟩
      have hbL : (b : K) ∈ localizationAt A q := hAL b.2
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        exact hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
      have e : (⟨(b : K), hbL⟩ : localizationAt A q) * ⟨(b : K)⁻¹, hx⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb0)
      have e1 := congrArg φ₁ e
      have e2 := congrArg φ₂ e
      rw [map_mul, map_one] at e1 e2
      rw [hEqOnA _ b.2 hbL] at e1
      calc φ₁ ⟨(b : K)⁻¹, hx⟩ = φ₁ ⟨(b : K)⁻¹, hx⟩ * (φ₂ ⟨(b : K), hbL⟩ * φ₂ ⟨(b : K)⁻¹, hx⟩) := by rw [e2, mul_one]
        _ = (φ₂ ⟨(b : K), hbL⟩ * φ₁ ⟨(b : K)⁻¹, hx⟩) * φ₂ ⟨(b : K)⁻¹, hx⟩ := by ring
        _ = φ₂ ⟨(b : K)⁻¹, hx⟩ := by rw [e1, one_mul]
  | algebraMap c => exact hk c
  | add y z hy hz ihy ihz =>
    show φ₁ (⟨y, hy⟩ + ⟨z, hz⟩) = φ₂ (⟨y, hy⟩ + ⟨z, hz⟩)
    rw [map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    show φ₁ (⟨y, hy⟩ * ⟨z, hz⟩) = φ₂ (⟨y, hy⟩ * ⟨z, hz⟩)
    rw [map_mul, map_mul, ihy, ihz]

end
end EvaluationOnCenter

namespace EvaluationOnCenter
section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → k}

theorem constantCoeffReduction_evalOnCenter_eq_of_sameGeometricCenter (hCy : UntiltFieldIsValued V) {P Q : UntiltPoint V k K' t} {R : Subalgebra k K'} (hcP : IsCenter P R)
    (hcQ : IsCenter Q R) (hsg : HasSameGeometricCenter P Q R) (x : R) :
    ∃ c : O, V.v c < 1 ∧ ∀ (ϖ : O) (hP : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ})
      (hQ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ}), V.v c ≤ V.v ϖ →
      constantCoeffReduction V P.ξ ϖ hP (evalOnCenter hCy P R hcP x) = constantCoeffReduction V Q.ξ ϖ hQ (evalOnCenter hCy Q R hcQ x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalOnCenter hCy P R hcP x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalOnCenter hCy Q R hcQ x)
  have hxP : (x : K') ∈ P.R := hcP.1 x.2
  have hxQ : (x : K') ∈ Q.R := hcQ.1 x.2
  have hPa : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) = P.η ⟨x, hxP⟩ := by
    rw [ha, algebraMap_evalOnCenter]
  have hlt := hsg.2.2 x hxP hxQ x.2 a hPa
  rw [← algebraMap_evalOnCenter hCy Q R hcQ x hxQ, ← hb, ← map_sub, ← map_sub, (hCy Q.ξ Q.dist).2.2.2.2.2.1,
    (hCy Q.ξ Q.dist).1] at hlt
  obtain ⟨c, hc1, hcm⟩ := exists_mem_span_teichmuller_of_untiltNorm_lt_one hlt
  refine ⟨c, hc1, fun ϖ hP hQ hle => ?_⟩
  rw [← ha, ← hb, constantCoeffReduction_mk, constantCoeffReduction_mk, Ideal.Quotient.eq]
  obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.mp hcm
  have hcc : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
    rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [← neg_sub, ← map_sub, ← huw, map_add, map_mul, map_mul, hcc]
  exact neg_mem (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_span_singleton_of_v_le hle)) (Ideal.mul_mem_left _ _ hQ))

end
end EvaluationOnCenter

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
