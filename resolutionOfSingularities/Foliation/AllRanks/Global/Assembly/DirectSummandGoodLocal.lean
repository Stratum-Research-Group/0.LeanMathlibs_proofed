import Mathlib
import Foliation.Statement.AnyRankReduction
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodBasisChange

universe u

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement.RationalCharts

section Alg

variable {k O : Type u} [Field k] [CommRing O] [Algebra k O] [IsLocalRing O]

theorem derivation_mem_maximalIdeal_smul_top [Module.Free O (KaehlerDifferential k O)]
    [Module.Finite O (KaehlerDifferential k O)] (X : Derivation k O O) (hX : ∀ a, X a ∈ maximalIdeal O) :
    X ∈ (maximalIdeal O) • (⊤ : Submodule O (Derivation k O O)) := by
  classical
  let e : (KaehlerDifferential k O →ₗ[O] O) ≃ₗ[O] Derivation k O O :=
    KaehlerDifferential.linearMapEquivDerivation k O
  let φ := e.symm X
  have heφ : e φ = X := e.apply_symm_apply X
  have hφD : ∀ a : O, φ (KaehlerDifferential.D k O a) = X a := by
    intro a
    rw [← heφ]
    rfl
  have hφm : ∀ ω, φ ω ∈ maximalIdeal O := by
    intro ω
    have hω : ω ∈ Submodule.span O (Set.range (KaehlerDifferential.D k O)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; rw [hφD]; exact hX a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_left _ _ hx
  let b := Module.Free.chooseBasis O (KaehlerDifferential k O)
  have hsum : φ = ∑ i, φ (b i) • b.coord i := by
    apply b.ext
    intro j
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  rw [← heφ, hsum, map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul]
  exact Submodule.smul_mem_smul (hφm _) Submodule.mem_top

theorem mem_maximalIdeal_smul_of_isCompl {TT C : Submodule O (Derivation k O O)} (h : IsCompl TT C)
    {X : Derivation k O O} (hXT : X ∈ TT)
    (hX : X ∈ (maximalIdeal O) • (⊤ : Submodule O (Derivation k O O))) :
    X ∈ (maximalIdeal O) • TT := by
  let p := Submodule.projectionOnto TT C h
  have key : ∀ Y ∈ (maximalIdeal O) • (⊤ : Submodule O (Derivation k O O)),
      ((p Y : TT) : Derivation k O O) ∈ (maximalIdeal O) • TT := by
    intro Y hY
    refine Submodule.smul_induction_on (p := fun Y => ((p Y : TT) : Derivation k O O) ∈ (maximalIdeal O) • TT) hY
      (fun a ha Z _ => ?_) (fun Y Z hY hZ => ?_)
    · rw [map_smul, Submodule.coe_smul]; exact Submodule.smul_mem_smul ha (p Z).2
    · rw [map_add, Submodule.coe_add]; exact add_mem hY hZ
  have h1 := key X hX
  rwa [show p X = ⟨X, hXT⟩ from Submodule.projectionOnto_apply_left h ⟨X, hXT⟩] at h1

theorem derivation_summand_free_finite_of_isCompl [IsNoetherianRing O] [Module.Free O (KaehlerDifferential k O)]
    [Module.Finite O (KaehlerDifferential k O)] {TT C : Submodule O (Derivation k O O)} (h : IsCompl TT C) :
    Module.Free O TT ∧ Module.Finite O TT := by
  let e : (KaehlerDifferential k O →ₗ[O] O) ≃ₗ[O] Derivation k O O :=
    KaehlerDifferential.linearMapEquivDerivation k O
  haveI : Module.Free O (Derivation k O O) := Module.Free.of_equiv e
  haveI : Module.Finite O (Derivation k O O) := Module.Finite.equiv e
  let p := Submodule.projectionOnto TT C h
  have hp : Function.Surjective p := fun y => ⟨y, Submodule.projectionOnto_apply_left h y⟩
  haveI hfin : Module.Finite O TT := Module.Finite.of_surjective p hp
  haveI : Module.Projective O TT :=
    Module.Projective.of_split TT.subtype p (Submodule.projectionOnto_comp_subtype h)
  haveI : Module.FinitePresentation O TT := Module.finitePresentation_of_finite ..
  exact ⟨Module.free_of_flat_of_isLocalRing, hfin⟩

theorem derivation_summand_free_finite_isStronglyGood_of_isCompl [IsNoetherianRing O] [Module.Free O (KaehlerDifferential k O)]
    [Module.Finite O (KaehlerDifferential k O)] {TT C : Submodule O (Derivation k O O)} (h : IsCompl TT C) :
    Module.Free O TT ∧ Module.Finite O TT ∧ IsStronglyGood TT := by
  obtain ⟨h1, h2⟩ := derivation_summand_free_finite_of_isCompl h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨c, f, hf⟩ := Local.GoodLocus.exists_isInvariantCotangentBasis TT
  refine ⟨0, c, fun j => Fin.elim0 j, f, fun j => Fin.elim0 j, ⟨fun j => Fin.elim0 j, ?_, fun _ _ j => Fin.elim0 j⟩,
    hf, fun j => Fin.elim0 j, fun cv hcv => (hcv (Subsingleton.elim _ _)).elim⟩
  intro Y hY
  refine ⟨fun j => Fin.elim0 j, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  exact mem_maximalIdeal_smul_of_isCompl h hY.1 (derivation_mem_maximalIdeal_smul_top Y hY.2)

end Alg

end Foliation.AllRanks.Global.Assembly
