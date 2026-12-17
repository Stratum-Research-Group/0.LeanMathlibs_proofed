import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TaylorDataSettings

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma trdeg_eq_card_of_separating {F : Type u} [Field F] [Algebra F K] {m : ℕ} (y : Fin m → K)
    (hi : AlgebraicIndependent F y)
    (hs : ∀ g : K, IsSeparable (IntermediateField.adjoin F (Set.range y)) g) :
    Algebra.trdeg F K = m := by
  have hal : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range y)) K :=
    ⟨fun g => (IsSeparable.isIntegral (hs g)).isAlgebraic⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hal
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.2 hal
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

variable {n j : ℕ}

def tail (t : Fin n → K) (hj : j ≤ n) : Fin (n - j) → K :=
  fun i => t ⟨j + i, by omega⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma algebraicIndependent_tail (t : Fin n → K) (hj : j ≤ n) (h : AlgebraicIndependent k t) :
    AlgebraicIndependent (adjoinInitial k t j) (tail t hj) := by
  have h1 := ((AlgebraicIndependent.iff_adjoin_image (x := t) {m : Fin n | (m : ℕ) < j}).1 h).2
  have h2 : AlgebraicIndependent (IntermediateField.adjoin k (t '' {m : Fin n | (m : ℕ) < j}))
      (fun i : ({m : Fin n | (m : ℕ) < j}ᶜ : Set (Fin n)) => t i) :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 h1
  let f : Fin (n - j) → ({m : Fin n | (m : ℕ) < j}ᶜ : Set (Fin n)) :=
    fun i => ⟨⟨j + i, by omega⟩, by simp⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h3 := Fin.ext_iff.1 (Subtype.ext_iff.1 hab)
    simp only [f] at h3
    exact Fin.ext (by omega)
  exact h2.comp f hf

lemma isSeparable_adjoin_tail (t : Fin n → K) (hj : j ≤ n)
    (h : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range t)) g) (g : K) :
    IsSeparable (IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj))) g := by
  have hy : ∀ i, tail t hj i ∈ IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj)) :=
    fun i => IntermediateField.subset_adjoin (adjoinInitial k t j) _ ⟨i, rfl⟩
  have hb : ∀ x (hx : x ∈ adjoinInitial k t j),
      x ∈ IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj)) :=
    fun x hx => (IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj))).algebraMap_mem
      (⟨x, hx⟩ : adjoinInitial k t j)
  have htm : ∀ m : Fin n, t m ∈ IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj)) := by
    intro m
    by_cases hm : (m : ℕ) < j
    · exact hb _ (IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩)
    · have h1 := hy ⟨(m : ℕ) - j, by omega⟩
      have h2 : tail t hj ⟨(m : ℕ) - j, by omega⟩ = t m := by
        simp only [tail]
        congr 1
        exact Fin.ext (by simp; omega)
      rwa [h2] at h1
  have hsub : IntermediateField.adjoin k (Set.range t) ≤
      (IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj))).restrictScalars k := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    exact (IntermediateField.mem_restrictScalars k).2 (htm m)
  have hle : ∀ x : K, x ∈ IntermediateField.adjoin k (Set.range t) →
      x ∈ IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj)) :=
    fun x hx => (IntermediateField.mem_restrictScalars k).1 (hsub hx)
  let F := IntermediateField.adjoin k (Set.range t)
  let L := IntermediateField.adjoin (adjoinInitial k t j) (Set.range (tail t hj))
  let φ : F →+* L :=
    { toFun := fun x => ⟨(x : K), hle _ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra F L := φ.toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsSeparable.tower_top L (h g)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P}

lemma point_mem_baseField_of_mem_adjoinInitial {κ : DiscQuotientKind} {β₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (L : FieldTower S₀ hj w₀ E) (st : IsQuotientCoordinates S₀ hj κ w₀ β₀) :
    ∀ h ∈ adjoinInitial k t j, L.η h ∈ L.K' := by
  have hgen : ∀ m : Fin j, L.η (t (Fin.castLE hj m)) ∈ L.K' := by
    intro m
    set hm : S₀.M := ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hmdef
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S₀.Φ hm) := ⟨‖(ι.comp S₀.M.val) hm‖, S₀.vc.contr hm⟩
    let f : L.O := ⟨S₀.Φ hm, (L.O_eq _).2 hbd⟩
    have hup : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj (subst w₀ (β₀ m)) := by
      rw [← (st.fac m).2]
      exact AnalyticFrames.FiberBlockHomogeneity.eq_extendVars_of_varsSubset_lt hj (S₀.base ⟨Fin.castLE hj m, m.2⟩)
    have h1 := L.K'_O f (β₀ m) (st.fac m).1 hup
    rwa [L.ξ_L hm f rfl] at h1
  let A : IntermediateField k E.Q :=
    { L.K' with
      algebraMap_mem' := fun c => by
        have := L.le₁ (algebraMap k P c)
        simpa using this }
  have hcomap : adjoinInitial k t j ≤ A.comap L.η := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hgen ⟨m, hm⟩
  intro h hh
  exact hcomap hh

end
end Desingularization.SemistableReduction.AffinoidFrames.TaylorDataSettings
