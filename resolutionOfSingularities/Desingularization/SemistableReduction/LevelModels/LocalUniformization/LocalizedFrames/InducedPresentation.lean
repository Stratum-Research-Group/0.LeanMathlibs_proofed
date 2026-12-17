import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeModelSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ringHom_eq_of_adjoin_eq_top {L : Type u} [CommRing L] (f g : K →+* L) (S : Set K) (hS : IntermediateField.adjoin k S = ⊤)
    (hk : ∀ c : k, f (algebraMap k K c) = g (algebraMap k K c)) (hfg : ∀ x ∈ S, f x = g x) (x : K) :
    f x = g x := by
  let F : IntermediateField k K :=
    { carrier := {x | f x = g x}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, map_mul, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_add, map_add, ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := hk
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *
        by_cases h0 : a = 0
        · simp [h0]
        · have h1 : g a * g a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
          have h2 : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
          calc f a⁻¹ = f a⁻¹ * (g a * g a⁻¹) := by rw [h1, mul_one]
            _ = (f a⁻¹ * f a) * g a⁻¹ := by rw [ha]; ring
            _ = g a⁻¹ := by rw [h2, one_mul] }
  have : IntermediateField.adjoin k S ≤ F := IntermediateField.adjoin_le_iff.2 hfg
  rw [hS] at this
  exact this (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

theorem familyAt_subset_of_dominates {V : ModelSpace vk K} (m : PresentationFamily V) {T U : Subalgebra vk.integer K} (hd : Dominates T U) : m.presentationsAt U ⊆ m.presentationsAt T := by
  rintro p ⟨j, rfl, R₀, hR₀, hdom⟩
  exact ⟨j, rfl, R₀, hR₀, dominates_trans hd hdom⟩

theorem familyAt_subset_of_dominates_of_isSeparatedVariety (hV : VarietyProperties vk) {V : ModelSpace vk K} (hX : IsSeparatedVariety V) (m : PresentationFamily V) {T U : Subalgebra vk.integer K} (hU : U ∈ V)
    (hT : CommutativeAlgebra.IsLocalSubalgebra T) (hd : Dominates T U) : m.presentationsAt T ⊆ m.presentationsAt U := by
  rintro p ⟨j, rfl, R₀, hR₀, hdom⟩
  have h0 : R₀ ∈ V := (m.chart j).2.1 hR₀
  have : R₀ = U := hV.dom_eq hX h0 hU hT hdom hd
  subst this
  exact ⟨j, rfl, R₀, hR₀, dominates_refl _⟩

theorem dominates_comap_comap (i : K →ₐ[k] K') {S R' : Subalgebra vk.integer K'} (hd : Dominates S R') :
    Dominates (S.comap (i.restrictScalars vk.integer)) (R'.comap (i.restrictScalars vk.integer)) := by
  refine ⟨fun x hx => hd.1 hx, ?_⟩
  rintro x ⟨hx, hnu⟩
  have : i x ∈ nonunitsIn S := hd.2 ⟨hx, fun hu => hnu ((isUnitIn_comap_iff i).2 hu)⟩
  exact ⟨this.1, fun hu => this.2 ((isUnitIn_comap_iff i).1 hu)⟩

theorem forall₂_of_forall₂_left {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    (H : ∀ a b c, P a b → Q a c → S b c) :
    ∀ {la : List α} {lb : List β} {lc : List γ}, List.Forall₂ P la lb → List.Forall₂ Q la lc → List.Forall₂ S lb lc
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h1 t1, List.Forall₂.cons h2 t2 =>
    List.Forall₂.cons (H _ _ _ h1 h2) (forall₂_of_forall₂_left H t1 t2)
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K₁ K₂ K₃ : Type u} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
  [Field K₃] [Algebra k K₃] {ι κ ι' : Type} {e : ι ⊕ κ ≃ ι'}

theorem isInducedPresentation_of_comp {i : K₁ →ₐ[k] K₂} {h : K₂ →ₐ[k] K₃} {v : ι → K₂} {v' : ι' → K₃}
    (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {p : LocalPresentation vk K₁} {p' : LocalPresentation vk K₂} {p'' : LocalPresentation vk K₃} (H1 : ExtendsPresentationFixingVars i v p p') (H2 : ExtendsPresentationFixingVars (h.comp i) v' p p'') :
    ExtendsPresentationFixingVars h (fun b => v' (e (Sum.inr b))) p' p'' := by
  cases p with | mk N τ id0 T ε fixT =>
  cases p' with | mk N' τ' id0' T' ε' fixT' =>
  cases p'' with | mk N'' τ'' id0'' T'' ε'' fixT'' =>
  obtain ⟨⟨hN1, hε1, ⟨_, hT1⟩, hc1⟩, hv1⟩ := H1
  obtain ⟨⟨hN2, hε2, ⟨_, hT2⟩, hc2⟩, hv2⟩ := H2
  simp only at hN1 hN2 hε1 hε2 hT1 hT2 hc1 hc2 hv1 hv2 ⊢
  subst hN1 hN2
  have hg : ∀ x ∈ Set.range i ∪ Set.range v, (τ''.toRingHom.comp h.toRingHom) x =
      ((MvPowerSeries.map h.toRingHom).comp τ'.toRingHom) x := by
    rintro _ (⟨y, rfl⟩ | ⟨a, rfl⟩)
    · ext d
      have h1 := (hc1 ⟨y, trivial⟩ d).2
      have h2 := (hc2 ⟨y, trivial⟩ d).2
      simp at h1 h2
      simp [MvPowerSeries.coeff_map, h1, h2]
    · simp [hv a, hv1 a, MvPowerSeries.map_C, hv2]
  have key : ∀ x : K₂, τ'' (h x) = MvPowerSeries.map h.toRingHom (τ' x) :=
    ringHom_eq_of_adjoin_eq_top (τ''.toRingHom.comp h.toRingHom) ((MvPowerSeries.map h.toRingHom).comp τ'.toRingHom)
      _ hgen (fun c => hg _ (Or.inl ⟨algebraMap k K₁ c, i.commutes c⟩)) hg
  refine ⟨⟨rfl, fun a => ?_, ⟨trivial, ?_⟩, fun f d => ⟨trivial, ?_⟩⟩, fun b => hv2 (e (Sum.inr b))⟩
  · simp [hε1, hε2]
  · simp at hT1 hT2 ⊢; rw [hT2, hT1]
  · simp [key, MvPowerSeries.coeff_map]
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B C : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem lifts_of_isCube (L : AlgebraicLemmas vk) (hb : IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    LiftsFamilies h (fun b => v' (e (Sum.inr b))) B.c.M C.c.M := by
  have hB := L.base
  have hV := L.var
  unfold LiftsFamilies
  refine forall₂_of_forall₂_left (fun mA mB mC P Q => ?_) hb.lifts hc.lifts
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := exists_mem_spec_cubeChart_of_mem_variety L hb hc hv hR''
  have hloc := NormalizedBlowupUniversalProperty.isLocalSubalgebra_of_isSeparatedVariety hB hV C.F.var hR''
  have hSR' : Dominates (R''.comap (h.restrictScalars vk.integer)) R' := dominates_comap_of_dominates_map h hd''
  have hSloc : CommutativeAlgebra.IsLocalSubalgebra (R''.comap (h.restrictScalars vk.integer)) := isLocalSubalgebra_comap h hloc
  have hcc : R''.comap ((h.comp i).restrictScalars vk.integer) = (R''.comap (h.restrictScalars vk.integer)).comap (i.restrictScalars vk.integer) := by ext x; exact Iff.rfl
  have hT : Dominates (R''.comap ((h.comp i).restrictScalars vk.integer)) (R'.comap (i.restrictScalars vk.integer)) := by rw [hcc]; exact dominates_comap_comap i hSR'
  have hTR : Dominates (R'.comap (i.restrictScalars vk.integer)) R := dominates_comap_of_dominates_map i hd'
  have hTloc : CommutativeAlgebra.IsLocalSubalgebra (R''.comap ((h.comp i).restrictScalars vk.integer)) := isLocalSubalgebra_comap _ hloc
  obtain ⟨PB1, PB2⟩ := P R' hR'B
  obtain ⟨QC1, QC2⟩ := Q R'' hR''
  constructor
  · intro p'' hp''
    obtain ⟨p, hp, hI2⟩ := QC1 p'' hp''
    have hp1 : p ∈ mA.presentationsAt R := familyAt_subset_of_dominates_of_isSeparatedVariety hV A.F.var mA hR hTloc (dominates_trans hT hTR) hp
    obtain ⟨p', hp', hI1⟩ := PB2 p (familyAt_subset_of_dominates mA hTR hp1)
    exact ⟨p', familyAt_subset_of_dominates mB hSR' hp', isInducedPresentation_of_comp hv hb.gen hI1 hI2⟩
  · intro p' hp'
    have hp'1 : p' ∈ mB.presentationsAt R' := familyAt_subset_of_dominates_of_isSeparatedVariety hV B.F.var mB hR'B hSloc hSR' hp'
    obtain ⟨p, hp, hI1⟩ := PB1 p' hp'1
    obtain ⟨p'', hp'', hI2⟩ := QC2 p (familyAt_subset_of_dominates mA hT hp)
    exact ⟨p'', hp'', isInducedPresentation_of_comp hv hb.gen hI1 hI2⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
