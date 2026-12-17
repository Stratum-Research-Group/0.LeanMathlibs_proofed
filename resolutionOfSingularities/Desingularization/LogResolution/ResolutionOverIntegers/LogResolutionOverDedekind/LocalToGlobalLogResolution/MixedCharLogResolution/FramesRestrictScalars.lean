import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteLocalBaseChange
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace FrameRestrictScalars

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem restrictSubalgebra_injective : Function.Injective (restrictSubalgebra (Λ := Λ) (Λ'' := Λ'') (K := K)) :=
  Subalgebra.restrictScalars_injective Λ''

theorem spanIn_restrictSubalgebra (R : Subalgebra Λ K) (S : Set K) : spanIn (restrictSubalgebra (Λ'' := Λ'') R) S = spanIn R S := by
  ext x
  constructor
  · intro hx
    change x ∈ Submodule.span (restrictSubalgebra (Λ'' := Λ'') R) S at hx
    change x ∈ Submodule.span R S
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      have : a • y = (⟨(a : K), a.2⟩ : R) • y := rfl
      rw [this]; exact Submodule.smul_mem _ _ hy
  · intro hx
    change x ∈ Submodule.span R S at hx
    change x ∈ Submodule.span (restrictSubalgebra (Λ'' := Λ'') R) S
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      have : a • y = (⟨(a : K), a.2⟩ : restrictSubalgebra (Λ'' := Λ'') R) • y := rfl
      rw [this]; exact Submodule.smul_mem _ _ hy

theorem iSup_fin_zero_eq {k : Type u} [CommRing k] [Algebra k K] (P : (Fin 0 → ℤ) → Submodule k K) :
    (⨆ l, P l) = P 0 := by
  rw [iSup_unique]; congr 1; exact Subsingleton.elim _ _

theorem isHomogeneous_iff_forall_mem_piece_zero {k : Type u} [CommRing k] [Algebra k K] (G : TorusGrading k K 0) (A : Subalgebra k K) :
    G.IsHomogeneous A ↔ ∀ x ∈ A, x ∈ G.pc 0 := by
  unfold TorusGrading.IsHomogeneous
  rw [iSup_fin_zero_eq (fun l => G.pc l ⊓ Subalgebra.toSubmodule A)]
  constructor
  · intro h x hx; exact (h hx).1
  · intro h x hx; exact ⟨h x hx, hx⟩

def trivialGradingRestrictScalars (G : TorusGrading Λ K 0) : TorusGrading Λ'' K 0 where
  pc l := (G.pc l).restrictScalars Λ''
  one := G.one
  mul := G.mul
  inv := G.inv
  indep := iSupIndep_subsingleton _
  frac := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := G.frac x
    rw [iSup_fin_zero_eq] at ha hb ⊢
    exact ⟨a, ha, b, hb, hb0, hx⟩

theorem isHomogeneous_trivialGradingRestrictScalars_iff (G : TorusGrading Λ K 0) (A : Subalgebra Λ K) :
    (trivialGradingRestrictScalars (Λ'' := Λ'') G).IsHomogeneous (restrictSubalgebra A) ↔ G.IsHomogeneous A := by
  rw [isHomogeneous_iff_forall_mem_piece_zero, isHomogeneous_iff_forall_mem_piece_zero]; rfl

end
end FrameRestrictScalars

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange.FrameRestrictScalars in
theorem framesRestrictScalars_of_charts_of_spaceNotions (hC : ChartsRestrictScalars.{u}) (hS : SpaceNotionsRestrictScalars.{u}) : FramesRestrictScalars.{u} := by
  intro Λ Λ'' K _ _ _ _ _ _ _ hB F
  obtain ⟨hC1, -, hC3, hC4, hC5⟩ := hC Λ Λ'' K hB
  obtain ⟨hS1, -, hS3, -, -, -, hS7, -⟩ := hS Λ Λ'' K hB
  have hI : ∀ (R : Subalgebra Λ K), idealSheafBaseChange (Λ'' := Λ'') F.π (restrictSubalgebra R) = F.π R := by
    intro R; show F.π (subalgebraAdjoin (restrictSubalgebra R)) = F.π R; rw [hC1 R]
  have hsp : ∀ (A : Subalgebra Λ K) (R : Subalgebra Λ'' K), R ∈ spec (restrictSubalgebra A) → ∃ R0 ∈ spec A, R = restrictSubalgebra R0 := by
    intro A R hR; rw [hC4 A] at hR; obtain ⟨R0, h0, rfl⟩ := hR; exact ⟨R0, h0, rfl⟩
  have hsub : ∀ (A : Subalgebra Λ K), spec A ⊆ F.X → spec (restrictSubalgebra (Λ'' := Λ'') A) ⊆ spaceRestrictScalars F.X := by
    intro A h; rw [hC4 A]; exact Set.image_mono h
  refine ⟨{
    X := spaceRestrictScalars F.X
    G := trivialGradingRestrictScalars F.G
    π := idealSheafBaseChange F.π
    var := (hS1 F.X).1 F.var
    inv := ?_
    idl := (hS3 F.X F.π F.var).1 F.idl
    πinv := ?_
    reg := ?_
    p := F.p
    p_prime := F.p_prime
    p_nonunit := ?_
    pπ := ?_
    πdeg0 := ?_ }, rfl, rfl, rfl⟩
  · rintro _ ⟨R0, hR0, rfl⟩
    obtain ⟨A, hA, hAi, hRA, hAX⟩ := F.inv R0 hR0
    refine ⟨restrictSubalgebra A, (hC3 A).1 hA, (isHomogeneous_trivialGradingRestrictScalars_iff F.G A).2 hAi, ?_, hsub A hAX⟩
    rw [hC4 A]; exact ⟨R0, hRA, rfl⟩
  · intro A'' hA'' hAi hAX
    obtain ⟨A, rfl⟩ := hC5 A'' hA''
    have hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A := (hC3 A).2 hA''
    have hAX' : spec A ⊆ F.X := by
      intro R hR
      have : restrictSubalgebra (Λ'' := Λ'') R ∈ spaceRestrictScalars F.X := hAX (by rw [hC4 A]; exact ⟨R, hR, rfl⟩)
      obtain ⟨R1, hR1, he⟩ := this
      rw [← restrictSubalgebra_injective he]; exact hR1
    obtain ⟨S, hSA, hSd, hSeq⟩ := F.πinv A hA ((isHomogeneous_trivialGradingRestrictScalars_iff F.G A).1 hAi) hAX'
    refine ⟨S, hSA, hSd, ?_⟩
    intro R hR
    obtain ⟨R0, hR0, rfl⟩ := hsp A R hR
    rw [hI, hSeq R0 hR0, spanIn_restrictSubalgebra]
  · rintro _ ⟨R0, hR0, rfl⟩ h1
    rw [hI] at h1
    have := (hS7 F.π R0).1 (F.reg R0 hR0 h1)
    exact this
  · intro hu
    apply F.p_nonunit
    have := hu.map (algebraMap Λ'' Λ)
    rwa [map_natCast] at this
  · rintro _ ⟨R0, hR0, rfl⟩
    rw [hI]; exact F.pπ R0 hR0
  · rintro _ ⟨R0, hR0, rfl⟩
    obtain ⟨A, hA, hAi, hRA, hAX, S, hSA, hSd, hSeq⟩ := F.πdeg0 R0 hR0
    refine ⟨restrictSubalgebra A, (hC3 A).1 hA, (isHomogeneous_trivialGradingRestrictScalars_iff F.G A).2 hAi, ?_, hsub A hAX, S, hSA, hSd, ?_⟩
    · rw [hC4 A]; exact ⟨R0, hRA, rfl⟩
    · intro R hR
      obtain ⟨R1, hR1, rfl⟩ := hsp A R hR
      rw [hI, hSeq R1 hR1, spanIn_restrictSubalgebra]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
