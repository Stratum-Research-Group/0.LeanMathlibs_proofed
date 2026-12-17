import Foliation.AllRanks.Local.LieAlgebroid.DegreeProjection

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem isHomogeneousDerivation_zero (al : Fin D.numBoundary → ℤ) : IsHomogeneousDerivation D al (0 : Derivation k E E) :=
  fun β z _ => by simpa using isHomogElem_zero (D := D) (β + al)

theorem isHomogeneousDerivation_add {al : Fin D.numBoundary → ℤ} {X Y : Derivation k E E} (hX : IsHomogeneousDerivation D al X)
    (hY : IsHomogeneousDerivation D al Y) : IsHomogeneousDerivation D al (X + Y) :=
  fun β z hz => by rw [Derivation.add_apply]; exact isHomogElem_add (hX β z hz) (hY β z hz)

theorem isHomogeneousDerivation_sum {al : Fin D.numBoundary → ℤ} {ι : Type*} (s : Finset ι) (X : ι → Derivation k E E)
    (h : ∀ j ∈ s, IsHomogeneousDerivation D al (X j)) : IsHomogeneousDerivation D al (∑ j ∈ s, X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousDerivation_zero (D := D) al
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogeneousDerivation_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isHomogeneousDerivation_smul_of_isHomogeneousOfDegree {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {a γ al : Fin D.numBoundary → ℤ} (hal : a + γ = al) {h : E}
    (hh : IsHomogeneousOfDegree D a h) {Φ : Derivation k E E} (hΦ : IsHomogeneousDerivation D γ Φ) : IsHomogeneousDerivation D al (h • Φ) := by
  have hn0 := n_ne_zero_of_isValidWithoutGoodOrDensity hv
  intro β z hz
  obtain ⟨c1, hc1, rfl⟩ := hh
  obtain ⟨c2, hc2, e2⟩ := hΦ β z hz
  refine ⟨c1 * c2, D.K.mul_mem hc1 hc2, ?_⟩
  rw [Derivation.smul_apply, smul_eq_mul, e2, ← hal]
  simp only [laurentMonomial_add_eq_mul hn0]; ring

section Comp3

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {ζ : E}
  {e' : ℕ} {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} {np : ℕ} {cp : Fin np → E}
  {τ : Fin np → Derivation k E E} {dn : Fin D.numBoundary → Derivation k E E} {dl : Fin e' → Derivation k E E}
  (hF : IsLogFrame D n np cp τ e' nl bl dn dl)

noncomputable def derivationComponent (hv : D.IsValidWithoutGoodOrDensity n ρ) (ζ : E) (c : Fin ρ → E) (a0 : Fin D.numBoundary → ℤ) : Derivation k E E :=
  ∑ j, degreeProjection D ζ a0 (c j) • foliationBasisDerivation hv j

include hv

theorem derivationComponent_mem_extendedFoliation (c : Fin ρ → E) (a0 : Fin D.numBoundary → ℤ) : derivationComponent hv ζ c a0 ∈ extendedFoliation D.K D.F :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (foliationBasisDerivation_mem_extendedFoliation hv j)

include hF

theorem derivation_ext_of_eq_on_cp_n_nl {Y1 Y2 : Derivation k E E} (h1 : ∀ p, Y1 (cp p) = Y2 (cp p))
    (h2 : ∀ i, Y1 (D.n i) / D.n i = Y2 (D.n i) / D.n i) (h3 : ∀ l, Y1 (nl l) = Y2 (nl l)) : Y1 = Y2 := by
  have hform := hF.2.2.2.2.2.2.1
  calc Y1 = ∑ p, Y1 (cp p) • τ p + ∑ i, (Y1 (D.n i) / D.n i) • dn i + ∑ l, Y1 (nl l) • dl l := hform Y1
    _ = ∑ p, Y2 (cp p) • τ p + ∑ i, (Y2 (D.n i) / D.n i) • dn i + ∑ l, Y2 (nl l) • dl l := by
      simp only [h1, h2, h3]
    _ = Y2 := (hform Y2).symm

theorem derivationComponent_apply_cp (c : Fin ρ → E) (a0 : Fin D.numBoundary → ℤ) (p : Fin np) :
    derivationComponent hv ζ c a0 (cp p) = degreeProjection D ζ a0 ((∑ j, c j • foliationBasisDerivation hv j) (cp p)) := by
  have hK : cp p ∈ D.K := mem_K_of_mem_O hv (hF.2.2.1 p)
  rw [derivationComponent, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, degreeProjection_sum_mul_of_mem_K a0 c _ fun j => foliationBasisDerivation_mem_K hv j _ hK]

theorem derivationComponent_apply_n_div (c : Fin ρ → E) (a0 : Fin D.numBoundary → ℤ) (i : Fin D.numBoundary) :
    derivationComponent hv ζ c a0 (D.n i) / D.n i = degreeProjection D ζ a0 ((∑ j, c j • foliationBasisDerivation hv j) (D.n i) / D.n i) := by
  rw [derivationComponent, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Finset.sum_div, Finset.sum_div]
  have e : ∀ (f : Fin ρ → E), ∑ j, f j * foliationBasisDerivation hv j (D.n i) / D.n i = ∑ j, f j * (foliationBasisDerivation hv j (D.n i) / D.n i) :=
    fun f => Finset.sum_congr rfl fun j _ => by ring
  rw [e, e, degreeProjection_sum_mul_of_mem_K a0 c _ fun j => (foliationBasisDerivation_boundary_div_mem_K hv j i).2]

theorem derivationComponent_apply_nl (hζ : IsPrimitiveRoot ζ D.rootOrder) (c : Fin ρ → E) (a0 : Fin D.numBoundary → ℤ) (l : Fin e') :
    derivationComponent hv ζ c a0 (nl l) = degreeProjection D ζ (a0 + bl l) ((∑ j, c j • foliationBasisDerivation hv j) (nl l)) := by
  have hh : ∀ j, IsHomogeneousOfDegree D (bl l) (foliationBasisDerivation hv j (nl l)) := fun j => by
    simpa using foliationBasisDerivation_isHomogeneousDerivation_zero hv j (bl l) (nl l) (hF.2.1.isHomogeneous l)
  choose κ hκ hκe using hh
  rw [derivationComponent, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply]
  simp only [hκe]
  have e : ∀ (f : Fin ρ → E), ∑ j, f j * (κ j * laurentMonomial D.n (bl l)) = (∑ j, f j * κ j) * laurentMonomial D.n (bl l) :=
    fun f => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e, ← degreeProjection_sum_mul_of_mem_K a0 c κ hκ, degreeProjection_mul_laurentMonomial_eq_shift hv hζ]

theorem isLogDerivation_derivationComponent (hζ : IsPrimitiveRoot ζ D.rootOrder) {c : Fin ρ → E} (hX : IsLogDerivation D.boundaryNormalization D.n (∑ j, c j • foliationBasisDerivation hv j)) (a0 : Fin D.numBoundary → ℤ) :
    IsLogDerivation D.boundaryNormalization D.n (derivationComponent hv ζ c a0) := by
  have hiff := hF.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3⟩ := (hiff _).1 hX
  refine (hiff _).2 ⟨fun p => ?_, fun i => ?_, fun l => ?_⟩
  · rw [derivationComponent_apply_cp hv hF]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ a0 (h1 p)).1
  · rw [derivationComponent_apply_n_div hv hF]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ a0 (h2 i)).1
  · rw [derivationComponent_apply_nl hv hF hζ]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ _ (h3 l)).1

theorem isHomogeneousDerivation_derivationComponent (hζ : IsPrimitiveRoot ζ D.rootOrder) {c : Fin ρ → E} (hX : IsLogDerivation D.boundaryNormalization D.n (∑ j, c j • foliationBasisDerivation hv j)) (a0 : Fin D.numBoundary → ℤ) :
    IsHomogeneousDerivation D a0 (derivationComponent hv ζ c a0) := by
  have hiff := hF.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3⟩ := (hiff _).1 hX
  rw [hF.2.2.2.2.2.2.1 (derivationComponent hv ζ c a0)]
  refine isHomogeneousDerivation_add (isHomogeneousDerivation_add ?_ ?_) ?_
  · refine isHomogeneousDerivation_sum _ _ fun p _ => isHomogeneousDerivation_smul_of_isHomogeneousOfDegree hv (add_zero a0) ?_ (hF.2.2.2.1 p).2.1
    rw [derivationComponent_apply_cp hv hF]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ a0 (h1 p)).2
  · refine isHomogeneousDerivation_sum _ _ fun i _ => isHomogeneousDerivation_smul_of_isHomogeneousOfDegree hv (add_zero a0) ?_ (hF.2.2.2.2.1 i).2.1
    rw [derivationComponent_apply_n_div hv hF]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ a0 (h2 i)).2
  · refine isHomogeneousDerivation_sum _ _ fun l _ => isHomogeneousDerivation_smul_of_isHomogeneousOfDegree hv (by abel : a0 + bl l + -bl l = a0) ?_ (hF.2.2.2.2.2.1 l).2.1
    rw [derivationComponent_apply_nl hv hF hζ]; exact (degreeProjection_mem_boundaryNormalization_isHomogeneousOfDegree hv hζ _ (h3 l)).2

theorem eq_sum_derivationComponent (hζ : IsPrimitiveRoot ζ D.rootOrder) [Fintype (KummerGradingGroup D)] {c : Fin ρ → E} (hX : IsLogDerivation D.boundaryNormalization D.n (∑ j, c j • foliationBasisDerivation hv j)) :
    ∑ j, c j • foliationBasisDerivation hv j = ∑ χ : KummerGradingGroup D, derivationComponent hv ζ c (kummerGradingRep χ) := by
  have hiff := hF.2.2.2.2.2.2.2
  obtain ⟨h1, h2, h3⟩ := (hiff _).1 hX
  refine derivation_ext_of_eq_on_cp_n_nl hv hF (fun p => ?_) (fun i => ?_) (fun l => ?_)
  · conv_rhs => rw [RuleLists.FrameDerivation.derivation_finsetSum_apply]
    simp only [derivationComponent_apply_cp hv hF]
    exact (sum_degreeProjection_kummerGradingRep_eq_self hv hζ (h1 p)).symm
  · conv_rhs => rw [RuleLists.FrameDerivation.derivation_finsetSum_apply, Finset.sum_div]
    simp only [derivationComponent_apply_n_div hv hF]
    exact (sum_degreeProjection_kummerGradingRep_eq_self hv hζ (h2 i)).symm
  · conv_rhs => rw [RuleLists.FrameDerivation.derivation_finsetSum_apply]
    simp only [derivationComponent_apply_nl hv hF hζ]
    have e : ∀ χ : KummerGradingGroup D, degreeProjection D ζ (kummerGradingRep χ + bl l) = degreeProjection D ζ (kummerGradingRep (χ + gradingDegree D (bl l))) := fun χ =>
      degreeProjection_congr_of_gradingDegree_eq hv hζ (by rw [gradingDegree_kummerGradingRep, gradingDegree_add_exponents, gradingDegree_kummerGradingRep])
    simp only [e]
    exact ((Fintype.sum_equiv (Equiv.addRight (gradingDegree D (bl l))) _
      (fun χ => degreeProjection D ζ (kummerGradingRep χ) ((∑ j, c j • foliationBasisDerivation hv j) (nl l))) (fun χ => rfl)).trans
      (sum_degreeProjection_kummerGradingRep_eq_self hv hζ (h3 l))).symm

end Comp3

end Foliation.AllRanks.Local.LieAlgebroid
