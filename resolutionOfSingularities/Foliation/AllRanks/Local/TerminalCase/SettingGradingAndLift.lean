import Foliation.AllRanks.Local.TerminalCase.SettingCompatibility
import Foliation.AllRanks.Local.TerminalCase.HomogeneousDecompositionOfNormalisation

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Curves.LocalToGlobal GradedData TowerCharts Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {S : StrictHenselianSetting k Ω E} {n ρ : ℕ}

def restrictExponents (hle : D.numBoundary ≤ S.dim) (a : Fin S.dim → ℤ) : Fin D.numBoundary → ℤ := fun i => a (Fin.castLE hle i)

def extendExponentsByZero (D : UniformizationData k Ω E) (S : StrictHenselianSetting k Ω E) (β : Fin D.numBoundary → ℤ) : Fin S.dim → ℤ :=
  fun l => if h : (l : ℕ) < D.numBoundary then β ⟨l, h⟩ else 0

theorem restrictExponents_extendExponentsByZero (hle : D.numBoundary ≤ S.dim) (β : Fin D.numBoundary → ℤ) : restrictExponents hle (extendExponentsByZero D S β) = β := by
  funext i; simp [restrictExponents, extendExponentsByZero, i.2]

theorem restrictExponents_add (hle : D.numBoundary ≤ S.dim) (a b : Fin S.dim → ℤ) : restrictExponents hle (a + b) = restrictExponents hle a + restrictExponents hle b := rfl

theorem monom_eq_laurentMonomial_restrictExponents (hle : D.numBoundary ≤ S.dim) (hr : D.numBoundary = S.numRoots) (hn : ∀ (i : Fin D.numBoundary) (l : Fin S.dim), (i : ℕ) = l → D.n i = S.regularParams l)
    (a : Fin S.dim → ℤ) : boundaryMonomial S a = Slicing.laurentMonomial D.n (restrictExponents hle a) := by
  unfold boundaryMonomial Slicing.laurentMonomial
  rw [← Finset.prod_filter]
  have hs : Finset.univ.filter (fun i : Fin S.dim => (i : ℕ) < S.numRoots) = Finset.univ.image (Fin.castLE hle) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨⟨l, by rw [hr]; exact h⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; rw [Fin.val_castLE, ← hr]; exact i.2
  rw [hs, Finset.prod_image (fun x _ y _ h => Fin.castLE_injective hle h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hn i (Fin.castLE hle i) (by rw [Fin.val_castLE])]
  rfl

theorem isHomog_iff_isHomogeneousOfDegree_restrictExponents (hle : D.numBoundary ≤ S.dim) (hC : SameTowerData S D) (a : Fin S.dim → ℤ) (h : E) :
    GradedData.IsHomogeneousOfDegree S a h ↔ Slicing.IsHomogeneousOfDegree D (restrictExponents hle a) h := by
  unfold GradedData.IsHomogeneousOfDegree Slicing.IsHomogeneousOfDegree
  rw [monom_eq_laurentMonomial_restrictExponents hle hC.r'_eq hC.n_eq, hC.K_eq]

theorem isHomogeneousDerivation_extendExponentsByZero (hle : D.numBoundary ≤ S.dim) (hC : SameTowerData S D) {al : Fin D.numBoundary → ℤ} {X : Derivation k E E}
    (hX : Slicing.IsHomogeneousDerivation D al X) : GradedData.IsHomogeneousDerivation S (extendExponentsByZero D S al) X := by
  intro b h hh
  rw [isHomog_iff_isHomogeneousOfDegree_restrictExponents hle hC] at hh ⊢
  rw [restrictExponents_add, restrictExponents_extendExponentsByZero, add_comm]
  exact hX _ _ hh

def restrictExponentsHom (hle : D.numBoundary ≤ S.dim) : (Fin S.dim → ℤ) →+ (Fin D.numBoundary → ℤ) where
  toFun := restrictExponents hle
  map_zero' := rfl
  map_add' _ _ := rfl

def gradingOfExponents (hle : D.numBoundary ≤ S.dim) : (Fin S.dim → ℤ) →+ LieAlgebroid.KummerGradingGroup D := (QuotientAddGroup.mk' (rationalExponents D)).comp (restrictExponentsHom hle)

theorem gradingOfExponents_apply (hle : D.numBoundary ≤ S.dim) (a : Fin S.dim → ℤ) : gradingOfExponents hle a = gradingDegree D (restrictExponents hle a) := rfl

theorem gradingOfExponents_extendExponentsByZero (hle : D.numBoundary ≤ S.dim) (β : Fin D.numBoundary → ℤ) : gradingOfExponents hle (extendExponentsByZero D S β) = gradingDegree D β := by
  rw [gradingOfExponents_apply, restrictExponents_extendExponentsByZero]

theorem gradingOfExponents_eq_zero_iff (hV : D.IsValidWithoutGoodOrDensity n ρ) (hle : D.numBoundary ≤ S.dim) (hC : SameTowerData S D) (a : Fin S.dim → ℤ) :
    gradingOfExponents hle a = 0 ↔ boundaryMonomial S a ∈ S.functionField := by
  have hn0 : ∀ i, D.n i ≠ 0 := n_ne_zero_of_isValidWithoutGoodOrDensity hV
  rw [monom_eq_laurentMonomial_restrictExponents hle hC.r'_eq hC.n_eq, ← hC.K_eq, gradingOfExponents_apply]
  constructor
  · intro h
    have := laurentMonomial_sub_mem_K_of_gradingDegree_eq hn0 (a := restrictExponents hle a) (b := 0) (by rw [h]; rfl)
    simpa using this
  · intro h
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure h)

theorem gradingOfExponents_surjective (hle : D.numBoundary ≤ S.dim) : Function.Surjective (gradingOfExponents hle (D := D) (S := S)) := by
  intro x
  obtain ⟨β, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨extendExponentsByZero D S β, by rw [gradingOfExponents_extendExponentsByZero]; rfl⟩

theorem isLogDerivation_boundaryNormalization_iff_isLogDerivation (hV : D.IsValidWithoutGoodOrDensity n ρ) (hSt : S.IsStandardRings) (hC : SameTowerData S D) (X : Derivation k E E) :
    Slicing.IsLogDerivation D.boundaryNormalization D.n X ↔ GradedData.IsLogDerivation S X := by
  have hO := mem_boundaryNormalization_iff_of_compat hV hSt hC
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h hh => (hO _).1 (h1 h ((hO _).2 hh)), fun i hi => ?_⟩
    obtain ⟨w, hw, e⟩ := h2 ⟨i, by rw [hC.r'_eq]; exact hi⟩
    refine ⟨w, (hO _).1 hw, ?_⟩
    rw [← hC.n_eq ⟨i, by rw [hC.r'_eq]; exact hi⟩ i rfl]; exact e
  · rintro ⟨h1, h2⟩
    have hle : D.numBoundary ≤ S.dim := hC.r'_eq ▸ hSt.numRoots_le
    refine ⟨fun h hh => (hO _).2 (h1 h ((hO _).1 hh)), fun i => ?_⟩
    obtain ⟨w, hw, e⟩ := h2 (Fin.castLE hle i) (by rw [Fin.val_castLE, ← hC.r'_eq]; exact i.2)
    refine ⟨w, (hO _).2 hw, ?_⟩
    rw [hC.n_eq i (Fin.castLE hle i) (by rw [Fin.val_castLE])]; exact e

theorem boundaryNat_eq_of_lt (hle : D.numBoundary ≤ S.dim) (hC : SameTowerData S D) (i : Fin D.numBoundary) : boundaryNat S (i : ℕ) = D.n i := by
  unfold boundaryNat
  rw [dif_pos (lt_of_lt_of_le i.2 hle)]
  exact (hC.n_eq i _ rfl).symm

theorem exists_matrix_lift_of_det_isUnit (hSt : S.IsStandardRings) {q : ℕ} (M : Matrix (Fin q) (Fin q) Ω) (hM : ∀ i j, M i j ∈ S.residueField)
    (hu : IsUnit M.det) : ∃ h : Matrix (Fin q) (Fin q) E,
      (∀ j l, h j l ∈ S.localRing ∧ S.residueEval (h j l) = M j l ∧ (M j l = 0 → h j l = 0)) ∧ h.det ≠ 0 ∧ (h.det)⁻¹ ∈ S.localRing := by
  have hres0 : S.residueMap 0 = 0 := (hSt.residueMap_eq_zero_iff 0 S.localRing.zero_mem).2 (Or.inl rfl)
  have hl : ∀ j l, ∃ x ∈ S.localRing, S.residueMap x = M j l ∧ (M j l = 0 → x = 0) := by
    intro j l
    by_cases h0 : M j l = 0
    · exact ⟨0, S.localRing.zero_mem, by rw [h0, hres0], fun _ => rfl⟩
    · obtain ⟨x, hx, e⟩ := hSt.residueMap_surj _ (hM j l)
      exact ⟨x, hx, e, fun h => absurd h h0⟩
  choose h hO hres h0 using hl
  let resR : S.localRing →+* Ω :=
    { toFun := fun x => S.residueMap x
      map_one' := by have := hSt.residueMap_algebraMap 1; simpa using this
      map_mul' := fun x y => hSt.residueMap_mul _ x.2 _ y.2
      map_zero' := hres0
      map_add' := fun x y => hSt.residueMap_add _ x.2 _ y.2 }
  obtain ⟨hM', hM'e⟩ : ∃ N : Matrix (Fin q) (Fin q) S.localRing, ∀ j l, ((N j l : S.localRing) : E) = h j l :=
    ⟨fun j l => ⟨h j l, hO j l⟩, fun _ _ => rfl⟩
  have hmap : resR.mapMatrix hM' = M := by
    ext j l; show S.residueMap (hM' j l : E) = M j l; rw [hM'e]; exact hres j l
  have hdet : (hM'.det : E) = Matrix.det (h : Matrix (Fin q) (Fin q) E) := by
    have := RingHom.map_det (S.localRing.val : S.localRing →+* E) hM'
    refine Eq.trans this ?_
    congr 1; ext j l; exact hM'e j l
  have hrd : S.residueMap (hM'.det : E) = M.det := by
    show resR hM'.det = M.det
    rw [RingHom.map_det, hmap]
  have hne : S.residueMap (hM'.det : E) ≠ 0 := by rw [hrd]; exact hu.ne_zero
  have hz := (hSt.residueMap_eq_zero_iff _ hM'.det.2).not.1 hne
  push Not at hz
  rw [hdet] at hz
  refine ⟨(h : Matrix (Fin q) (Fin q) E), fun j l => ⟨hO j l, ?_, h0 j l⟩, hz.1, hz.2⟩
  rw [hSt.residueEval_eq_residueMap _ (hO j l)]; exact hres j l

end Foliation.AllRanks.Local.TerminalCase
