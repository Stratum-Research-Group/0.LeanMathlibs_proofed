import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedTaylorMapAndExchange
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableExchange

variable {L : Type*} [Field L]

theorem exists_pow_isSeparable {E : Type*} [Field E] [Algebra E L] (q : ℕ) [ExpChar E q] {x : L}
    (hx : IsAlgebraic E x) : ∃ n, IsSeparable E (x ^ q ^ n) := by
  have hirr : Irreducible (minpoly E x) := minpoly.irreducible hx.isIntegral
  obtain ⟨g, hg, m, hgm⟩ := hirr.hasSeparableContraction q
  refine ⟨m, ?_⟩
  have h0 : aeval (x ^ q ^ m) g = 0 := by
    rw [← expand_aeval, hgm, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd E _ h0)

theorem isSeparable_pow_of_le {E : Type*} [Field E] [Algebra E L] (q : ℕ) {x : L} {n m : ℕ}
    (hnm : n ≤ m) (h : IsSeparable E (x ^ q ^ n)) : IsSeparable E (x ^ q ^ m) := by
  rw [← mem_separableClosure_iff] at h ⊢
  have : x ^ q ^ m = (x ^ q ^ n) ^ q ^ (m - n) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hnm]
  rw [this]
  exact pow_mem h _

theorem isSeparable_map {A B : Type*} [Field A] [Field B] [Algebra A L] [Algebra B L]
    (φ : L →+* L) (ψ : A →+* B) (hψ : ∀ c, algebraMap B L (ψ c) = φ (algebraMap A L c))
    {x : L} (hx : IsSeparable A x) : IsSeparable B (φ x) := by
  have hsep : ((minpoly A x).map ψ).Separable := Polynomial.Separable.map hx
  have h0 : aeval (φ x) ((minpoly A x).map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap B L).comp ψ = φ.comp (algebraMap A L) := RingHom.ext hψ
    rw [this, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact hsep.of_dvd (minpoly.dvd B _ h0)

theorem isAlgebraic_of_injective_ringHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R L] [Algebra S L]
    (f : R →+* S) (hf : Function.Injective f) (hfS : ∀ r, algebraMap S L (f r) = algebraMap R L r)
    {x : L} (hx : IsAlgebraic R x) : IsAlgebraic S x := by
  let := f.toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r => (hfS r).symm
  exact hx.extendScalars hf

theorem algebraicIndependent_of_injective_ringHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R L] [Algebra S L]
    (f : R →+* S) (hf : Function.Injective f) (hfS : ∀ r, algebraMap S L (f r) = algebraMap R L r)
    {ι : Type*} {x : ι → L} (hx : AlgebraicIndependent S x) : AlgebraicIndependent R x := by
  let := f.toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r => (hfS r).symm
  exact hx.restrictScalars hf

def inclusionRingHom (L : Type*) [Field L] {R S : Type*} [CommRing R] [CommRing S] [Algebra R L] [Algebra S L]
    (hinj : Function.Injective (algebraMap S L))
    (f : R → S) (hf : ∀ r, algebraMap S L (f r) = algebraMap R L r) : R →+* S where
  toFun := f
  map_one' := hinj (by rw [hf]; simp)
  map_mul' a b := hinj (by rw [hf]; simp [hf])
  map_zero' := hinj (by rw [hf]; simp)
  map_add' a b := hinj (by rw [hf]; simp [hf])

section
variable {k : Type*} [Field k] [Algebra k L]

theorem isAlgebraic_of_algebraAdjoin_le {F E : IntermediateField k L} (hF : F ≤ E) {T : Set L} (hT : T ⊆ E)
    {x : L} (hx : IsAlgebraic (Algebra.adjoin F T) x) : IsAlgebraic E x := by
  have hle : Algebra.adjoin F T ≤ (IntermediateField.extendScalars hF).toSubalgebra :=
    Algebra.adjoin_le (fun y hy => hT hy)
  refine isAlgebraic_of_injective_ringHom
    (inclusionRingHom L Subtype.val_injective (fun y : Algebra.adjoin F T => (⟨y, hle y.2⟩ : E)) fun _ => rfl)
    ?_ (fun _ => rfl) hx
  intro a b h
  exact Subtype.ext (congrArg Subtype.val h :)

theorem algebraicIndependent_adjoin_union_of_algebraAdjoin {F : IntermediateField k L} {T : Set L} {ι : Type*} {x : ι → L}
    (hx : AlgebraicIndependent (Algebra.adjoin F T) x) :
    AlgebraicIndependent (IntermediateField.adjoin k ((F : Set L) ∪ T)) x := by
  have h1 : AlgebraicIndependent (IntermediateField.adjoin F T) x :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr hx
  have hmem : ∀ y ∈ IntermediateField.adjoin k ((F : Set L) ∪ T),
      y ∈ IntermediateField.adjoin F T := by
    intro y hy
    rw [← IntermediateField.restrictScalars_adjoin] at hy
    exact hy
  refine algebraicIndependent_of_injective_ringHom
    (inclusionRingHom L Subtype.val_injective (fun y : IntermediateField.adjoin k ((F : Set L) ∪ T) =>
      (⟨y, hmem y y.2⟩ : IntermediateField.adjoin F T)) fun _ => rfl) ?_ (fun _ => rfl) h1
  intro a b h
  exact Subtype.ext (congrArg Subtype.val h :)
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableExchange
