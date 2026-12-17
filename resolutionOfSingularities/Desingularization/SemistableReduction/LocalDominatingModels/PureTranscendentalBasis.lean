import Desingularization.SemistableReduction.LocalDominatingModels.RescaleDivByVar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
universe u
variable {k : Type u} [Field k]

section
open IntermediateField
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isSeparable_apply_of_isSeparable_adjoin (i : K →ₐ[k] K') {ι : Type} (x : ι → K) (L : IntermediateField k K') (hL : ∀ a, i (x a) ∈ L)
    (f : K) (hf : IsSeparable (adjoin k (Set.range x)) f) : IsSeparable L (i f) := by
  set F0 := adjoin k (Set.range x)
  have hle : F0.map i ≤ L := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hL a
  have hmem : ∀ y : F0, i y ∈ L := fun y => hle ⟨y, y.2, rfl⟩
  let φ : F0 →+* L :=
    { toFun := fun y => ⟨i y, hmem y⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hsep : ((minpoly F0 f).map φ).Separable := (show (minpoly F0 f).Separable from hf).map
  have hcomp : (algebraMap L K').comp φ = i.toRingHom.comp (algebraMap F0 K) := by
    ext y; rfl
  have hev : Polynomial.aeval (i f) ((minpoly F0 f).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have h0 := minpoly.aeval F0 f
    rw [Polynomial.aeval_def] at h0
    have h1 := Polynomial.hom_eval₂ (minpoly F0 f) (algebraMap F0 K) (i : K →+* K') f
    rw [h0, map_zero] at h1
    exact h1.symm
  exact hsep.of_dvd (minpoly.dvd L (i f) hev)

theorem isSeparablyGenerated_sumElim_of_isPureTranscendentalBasis (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsPureTranscendentalBasis i ![T]) (hs : IsSeparablyGenerated k x) :
    IsSeparablyGenerated k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro g
  set L := adjoin k (Set.range (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)))
  have hT : T ∈ L := subset_adjoin _ _ ⟨Sum.inr (), rfl⟩
  have hx : ∀ a, i (x a) ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inl a, rfl⟩
  have htop : (separableClosure L K').restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hv.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · show i f ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_apply_of_isSeparable_adjoin i x L hx f (hs f)
    · show ![T] a ∈ separableClosure L K'
      rw [mem_separableClosure_iff, Fin.fin_one_eq_zero a]
      exact isSeparable_algebraMap (⟨T, hT⟩ : L)
  have hg : g ∈ (separableClosure L K').restrictScalars k := htop ▸ mem_top
  exact mem_separableClosure_iff.1 hg

end

theorem isPureTranscendentalBasis_of_algebraicIndependent {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {T : K'}
    (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsPureTranscendentalBasis i ![T] := by
  have hr : Set.range ![T] = Set.range (fun _ : Unit => T) := by
    ext x; simp [Set.range_const]
  refine ⟨?_, by rw [hr]; exact h2⟩
  have : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  rw [this]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem expand_apply_eq_rescaleRenameAlgHom (hB : DeformationExtensionProperties k) (hSep : BirationalAlgebra.LogCharts.LogCoordSeparatingTranscendenceBasis k) {K K' : Type u} [Field K] [Algebra k K] [Field K']
    [Algebra k K'] (i : K →ₐ[k] K') (T : K') {π : Desingularization.LogRegularModels.IdealSheaf k K} {y : Subalgebra k K} (hy : BirationalAlgebra.IsPoint y)
    (C₂ : Desingularization.LogRegularModels.LogCoordinates y (π y)) (τ₂ : SeriesAlgHom k K (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d)) (hm₂ : IsDeformation τ₂) (hT₂ : IsLogTranslation C₂ 1 τ₂)
    (q : LocalPresentation k K') (e₂ : (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d) ≃ Fin q.N)
    (he : ∀ a, q.τ (i (C₂.e a)) = C (i (C₂.e a)) * (1 + C T * X (e₂ (Sum.inl a))))
    (hyc : ∀ a, q.τ (i (C₂.y a)) = C (i (C₂.y a)) + C T * X (e₂ (Sum.inr (Sum.inl a))))
    (hW : ∀ a, q.τ (i (C₂.W a)) = C (i (C₂.W a)) + C T * X (e₂ (Sum.inr (Sum.inr a)))) :
    ∀ f, q.τ (i f) = BallPresentations.rescaleRenameAlgHom i T e₂.symm τ₂ f := by
  have hsep : IsSeparablyGenerated k (logCoordFamily C₂) := by
    apply BallPresentations.isSeparablyGenerated_of_range_eq _ (LogSubmersiveTaylorSubstitution.isSeparablyGenerated_logCoordFamily hSep hy C₂)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have h := hB.uniq (logCoordFamily C₂) (q.τ.comp i) (BallPresentations.rescaleRenameAlgHom i T e₂.symm τ₂) hsep
    (fun f => by rw [AlgHom.comp_apply, q.id0, BallPresentations.constantCoeff_rescaleRenameAlgHom i T e₂.symm τ₂ hm₂])
    (fun a => by
      have hx := BallPresentations.rescaleRenameAlgHom_coord i T e₂.symm τ₂ (logCoordFamily C₂) (unitCoordIndicator C₂) (translatesCoords_of_isLogTranslation C₂ τ₂ hT₂) (e₂ a)
      simp only [Equiv.symm_apply_apply] at hx
      rw [AlgHom.comp_apply, hx]
      rcases a with a | a | a
      · simpa [logCoordFamily, unitCoordIndicator] using he a
      · simpa [logCoordFamily, unitCoordIndicator] using hyc a
      · simpa [logCoordFamily, unitCoordIndicator] using hW a)
  intro f
  exact congrArg (fun φ : K →ₐ[k] MvPowerSeries (Fin q.N) K' => φ f) h

end Desingularization.SemistableReduction.Cubes.BallPresentationCoeffsIndependent
