import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.StandardEtaleSections
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.EtaleLiftUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {V : Scheme.{u}} {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.range_subset_of_closedPoint_mem [IsLocalRing C] {X : Scheme.{u}} (s : Spec (CommRingCat.of C) ⟶ X) (W : X.Opens)
    (hW : s.base (IsLocalRing.closedPoint C) ∈ W) : Set.range s.base ⊆ (W : Set X) := by
  rintro _ ⟨x, rfl⟩
  have hsp : x ⤳ IsLocalRing.closedPoint C := IsLocalRing.specializes_closedPoint x
  exact (hsp.map s.base.hom.2).mem_open W.2 hW

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.specMap_base_surjective_of_sq_eq_bot (ρ : B →+* C) (hρ : Function.Surjective ρ) (hK : RingHom.ker ρ ^ 2 = ⊥)
    (y : Spec (CommRingCat.of B)) : ∃ x : Spec (CommRingCat.of C), (Spec.map (CommRingCat.ofHom ρ)).base x = y := by
  have hq : RingHom.ker ρ ≤ y.asIdeal := by
    intro z hz
    have : z ^ 2 ∈ RingHom.ker ρ ^ 2 := Ideal.pow_mem_pow hz 2
    rw [hK, Ideal.mem_bot] at this
    exact y.2.mem_of_pow_mem 2 (by rw [this]; exact y.asIdeal.zero_mem)
  have : (y.asIdeal.map ρ).IsPrime := by
    have := y.2
    exact Ideal.map_isPrime_of_surjective hρ hq
  refine ⟨⟨y.asIdeal.map ρ, inferInstance⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.comap ρ (y.asIdeal.map ρ) = y.asIdeal
  rw [Ideal.comap_map_of_surjective ρ hρ, sup_eq_left]
  exact le_trans (by rw [← RingHom.ker_eq_comap_bot]) hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.etale_lift_unique_of_sq_eq_bot [IsLocalRing C] (c : Spec (CommRingCat.of R) ⟶ V) [Etale c] (ρ : B →+* C)
    (hρ : Function.Surjective ρ) (hK : RingHom.ker ρ ^ 2 = ⊥) (η η' : R →+* B) (h1 : ρ.comp η = ρ.comp η')
    (h2 : Spec.map (CommRingCat.ofHom η) ≫ c = Spec.map (CommRingCat.ofHom η') ≫ c) : η = η' := by
  let a := Spec.map (CommRingCat.ofHom η) ≫ c
  let s : Spec (CommRingCat.of B) ⟶ pullback a c :=
    pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom η)) (by simp [a])
  let s' : Spec (CommRingCat.of B) ⟶ pullback a c :=
    pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom η')) (by simp [a, h2])
  have hs₀ : Spec.map (CommRingCat.ofHom ρ) ≫ s = Spec.map (CommRingCat.ofHom ρ) ≫ s' := by
    apply pullback.hom_ext
    · simp only [s, s', Category.assoc, pullback.lift_fst]
    · simp only [s, s', Category.assoc, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1]
  let s₀ := Spec.map (CommRingCat.ofHom ρ) ≫ s
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    (pullback a c).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (s₀.base (IsLocalRing.closedPoint C))) isOpen_univ
  have hW : IsAffineOpen W := hW
  have hr0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.range_subset_of_closedPoint_mem s₀ W hzW
  have hr : ∀ t : Spec (CommRingCat.of B) ⟶ pullback a c, Spec.map (CommRingCat.ofHom ρ) ≫ t = s₀ →
      Set.range t.base ⊆ Set.range hW.fromSpec.base := by
    intro t ht
    rw [hW.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.specMap_base_surjective_of_sq_eq_bot ρ hρ hK y
    apply hr0
    refine ⟨x, ?_⟩
    rw [← ht]; rfl
  let φ : B →+* Γ(pullback a c, W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen (pullback.fst a c) W
  have hφ : Spec.map (CommRingCat.ofHom φ) = hW.fromSpec ≫ pullback.fst a c :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.fromSpec_comp_eq_spec_structureMapOnOpen (pullback.fst a c) hW).symm
  let τ : Γ(pullback a c, W) →+* B := (Spec.preimage (IsOpenImmersion.lift hW.fromSpec s (hr s rfl))).hom
  let τ' : Γ(pullback a c, W) →+* B := (Spec.preimage (IsOpenImmersion.lift hW.fromSpec s' (hr s' hs₀.symm))).hom
  have hτ : Spec.map (CommRingCat.ofHom τ) ≫ hW.fromSpec = s := by
    simp only [τ, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hτ' : Spec.map (CommRingCat.ofHom τ') ≫ hW.fromSpec = s' := by
    simp only [τ', CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hsec : ∀ (t : Γ(pullback a c, W) →+* B) (st : Spec (CommRingCat.of B) ⟶ pullback a c),
      Spec.map (CommRingCat.ofHom t) ≫ hW.fromSpec = st → st ≫ pullback.fst a c = 𝟙 _ → t.comp φ = RingHom.id B := by
    intro t st ht hst
    have : Spec.map (CommRingCat.ofHom (t.comp φ)) = Spec.map (CommRingCat.ofHom (RingHom.id B)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hφ, ← Category.assoc, ht, hst]
      exact (Spec.map_id _).symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  have hτφ := hsec τ s hτ (pullback.lift_fst _ _ _)
  have hτφ' := hsec τ' s' hτ' (pullback.lift_fst _ _ _)
  have hρτ : ρ.comp τ = ρ.comp τ' := by
    have : Spec.map (CommRingCat.ofHom (ρ.comp τ)) ≫ hW.fromSpec =
        Spec.map (CommRingCat.ofHom (ρ.comp τ')) ≫ hW.fromSpec := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
        Category.assoc, hτ, hτ', hs₀]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 this))
  let _ : Algebra B Γ(pullback a c, W) := φ.toAlgebra
  have : Algebra.Etale B Γ(pullback a c, W) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnOpen_etale (pullback.fst a c) hW
  let T : Γ(pullback a c, W) →ₐ[B] B :=
    { toRingHom := τ
      commutes' := fun b => by change τ (φ b) = b; rw [← RingHom.comp_apply, hτφ]; rfl }
  let T' : Γ(pullback a c, W) →ₐ[B] B :=
    { toRingHom := τ'
      commutes' := fun b => by change τ' (φ b) = b; rw [← RingHom.comp_apply, hτφ']; rfl }
  have hTT : T = T' := by
    apply Algebra.FormallyUnramified.comp_injective (RingHom.ker ρ) hK
    ext x
    change Ideal.Quotient.mk _ (τ x) = Ideal.Quotient.mk _ (τ' x)
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hρτ x
  have hss : s = s' := by
    rw [← hτ, ← hτ']
    have : τ = τ' := congrArg AlgHom.toRingHom hTT
    rw [this]
  have : Spec.map (CommRingCat.ofHom η) = Spec.map (CommRingCat.ofHom η') := by
    have e1 : s ≫ pullback.snd a c = Spec.map (CommRingCat.ofHom η) := pullback.lift_snd _ _ _
    have e2 : s' ≫ pullback.snd a c = Spec.map (CommRingCat.ofHom η') := pullback.lift_snd _ _ _
    rw [← e1, ← e2, hss]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.EtaleLiftUniqueness
