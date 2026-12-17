import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Set
universe u

namespace LevelModels
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

variable (F : EquivariantBoundaryVariety Λ K 0)
def LevelSpace : ℕ → Type u
  | 0 => NormSphere F
  | _+1 => PEmpty
@[reducible] noncomputable def levelTopology : ∀ i, TopologicalSpace (LevelSpace F i)
  | 0 => NormSphere.topology F
  | _+1 => ⊥
def LevelIdeal : ℕ → Type u
  | 0 => RationalIdeal F
  | _+1 => PUnit
def LevelModel : ℕ → Type u
  | 0 => StableModel F
  | _+1 => PUnit
variable {F} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (h : NormSphereGermAxioms F)

include h in
theorem compactSpace_levelSpace : ∀ i, @CompactSpace (LevelSpace F i) (levelTopology F i)
  | 0 => h.1
  | _+1 => @CompactSpace.mk _ ⊥ (by
      rw [Set.univ_eq_empty_iff.2 (inferInstanceAs (IsEmpty PEmpty))]; exact @isCompact_empty _ ⊥)
include h in
theorem hausdorffSpace_levelSpace : ∀ i, @T2Space (LevelSpace F i) (levelTopology F i)
  | 0 => h.2.1
  | _+1 => @T2Space.mk _ ⊥ (fun x => (x : PEmpty).elim)
def levelProjection (i : ℕ) : LevelSpace F (i+1) → LevelSpace F i := fun x => (x : PEmpty).elim
theorem continuous_restrictLevel (i : ℕ) : @Continuous _ _ (levelTopology F (i+1)) (levelTopology F i) (levelProjection i) := continuous_bot
noncomputable def levelLogNorm : ∀ {i}, LevelIdeal F i → LevelSpace F i → ℝ
  | 0, a, w => logNorm a w
  | _+1, _, w => (w : PEmpty).elim
include h in
theorem continuous_logIdealNorm : ∀ {i} (J : LevelIdeal F i), @Continuous _ _ (levelTopology F i) _ (levelLogNorm J)
  | 0, J => h.2.2.1 J
  | _+1, _ => continuous_bot
include hP hM in
theorem logIdealNorm_nonpos : ∀ {i} (J : LevelIdeal F i) w, levelLogNorm J w ≤ 0
  | 0, J, w => logNorm_nonpos hP hM J w
  | _+1, _, w => (w : PEmpty).elim
def levelIdealOne : ∀ i, LevelIdeal F i
  | 0 => rationalIdealOne hM
  | _+1 => PUnit.unit
def levelBoundaryIdeal : ∀ i, LevelIdeal F i
  | 0 => boundaryRationalIdeal hM
  | _+1 => PUnit.unit
def levelIdealMul : ∀ {i}, LevelIdeal F i → LevelIdeal F i → LevelIdeal F i
  | 0, a, b => rationalIdealMul hM a b
  | _+1, _, _ => PUnit.unit
def levelIdealSup : ∀ {i}, LevelIdeal F i → LevelIdeal F i → LevelIdeal F i
  | 0, a, b => rationalIdealSup hM a b
  | _+1, _, _ => PUnit.unit
def levelIdealPow : ∀ {i}, LevelIdeal F i → {q : ℚ // 0 < q} → LevelIdeal F i
  | 0, a, q => rationalIdealPow hM a q
  | _+1, _, _ => PUnit.unit
def levelCoordinate : ∀ i, Fin i → LevelIdeal F i
  | 0 => Fin.elim0
  | _+1 => fun _ => PUnit.unit
def levelModelIdeal : ∀ {i}, LevelModel F i → LevelIdeal F i
  | 0, s => rationalIdealOfModel s
  | _+1, _ => PUnit.unit
noncomputable def levelSeenSet : ∀ {i}, LevelModel F i → LevelIdeal F i → Set (LevelSpace F i)
  | 0, s, J => principalLocusLevelZero s J
  | _+1, _, _ => ∅
include hM in
theorem nonempty_stableIdeal : ∀ i, Nonempty (LevelModel F i)
  | 0 => ⟨⟨F.π, isAdmissibleIdeal_boundaryIdeal hM⟩⟩
  | _+1 => ⟨PUnit.unit⟩
end LevelModels
namespace LevelModels
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {F : EquivariantBoundaryVariety Λ K 0} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (h : NormSphereGermAxioms F)

include hP in
theorem logIdealNorm_one : ∀ i (w : LevelSpace F i), levelLogNorm (levelIdealOne hM i) w = 0
  | 0, w => logNorm_rationalIdealOne hP hM w
  | _+1, w => (w : PEmpty).elim
include hP in
theorem logIdealNorm_boundaryIdeal : ∀ i (w : LevelSpace F i), levelLogNorm (levelBoundaryIdeal hM i) w = -1
  | 0, w => logNorm_boundaryRationalIdeal hP hM w
  | _+1, w => (w : PEmpty).elim
include hP in
theorem logIdealNorm_mul : ∀ {i} (a b : LevelIdeal F i) w, levelLogNorm (levelIdealMul hM a b) w = levelLogNorm a w + levelLogNorm b w
  | 0, a, b, w => logNorm_rationalIdealMul hP hM a b w
  | _+1, _, _, w => (w : PEmpty).elim
include hP in
theorem logIdealNorm_sup : ∀ {i} (a b : LevelIdeal F i) w, levelLogNorm (levelIdealSup hM a b) w = max (levelLogNorm a w) (levelLogNorm b w)
  | 0, a, b, w => logNorm_rationalIdealSup hP hM a b w
  | _+1, _, _, w => (w : PEmpty).elim
include hP in
theorem logIdealNorm_pow : ∀ {i} (a : LevelIdeal F i) q w, levelLogNorm (levelIdealPow hM a q) w = (q.1 : ℝ) * levelLogNorm a w
  | 0, a, q, w => logNorm_rationalIdealPow hP hM a q w
  | _+1, _, _, w => (w : PEmpty).elim
theorem isOpen_levelSeenSet : ∀ {i} (s : LevelModel F i) J, @IsOpen _ (levelTopology F i) (levelSeenSet s J)
  | 0, s, J => isOpen_seenLocus s J
  | _+1, _, _ => @isOpen_empty _ ⊥
include hP in
theorem seenLocus_subset_unit : ∀ {i} (s : LevelModel F i) J, levelSeenSet s J ⊆ levelSeenSet s (levelIdealOne hM i)
  | 0, s, J => seenLocus_subset_rationalIdealOne hP hM s J
  | _+1, _, _ => empty_subset _
include h in
theorem seenLocus_unit_subset_self : ∀ {i} (s : LevelModel F i), levelSeenSet s (levelIdealOne hM i) ⊆ levelSeenSet s (levelModelIdeal s)
  | 0, s => seenLocus_one_subset_rationalIdealOfModel hM h s
  | _+1, _ => empty_subset _
include h in
theorem seenLocus_unit_subset_boundaryIdeal : ∀ {i} (s : LevelModel F i), levelSeenSet s (levelIdealOne hM i) ⊆ levelSeenSet s (levelBoundaryIdeal hM i)
  | 0, s => seenLocus_one_subset_boundaryRationalIdeal hM h s
  | _+1, _ => empty_subset _
theorem seenLocus_unit_subset_coordIdeal : ∀ {i} (s : LevelModel F i) l, levelSeenSet s (levelIdealOne hM i) ⊆ levelSeenSet s (levelCoordinate i l)
  | 0, _, l => l.elim0
  | _+1, _, _ => empty_subset _
include h in
theorem levelSeenSet_trans : ∀ {i} (t s : LevelModel F i) J, levelSeenSet t (levelModelIdeal s) ∩ levelSeenSet s J ⊆ levelSeenSet t J
  | 0, t, s, J => seenLocus_trans h t s J
  | _+1, _, _, _ => inter_subset_left
include h in
theorem seenLocus_mul : ∀ {i} (s : LevelModel F i) a b, levelSeenSet s (levelIdealMul hM a b) = levelSeenSet s a ∩ levelSeenSet s b
  | 0, s, a, b => seenLocus_rationalIdealMul hM h s a b
  | _+1, _, _, _ => (inter_self _).symm
include h in
theorem seenLocus_inter_subset_sup : ∀ {i} (s : LevelModel F i) a b, levelSeenSet s a ∩ levelSeenSet s b ⊆ levelSeenSet s (levelIdealSup hM a b)
  | 0, s, a, b => inter_seenLocus_subset_rationalIdealSup hM h s a b
  | _+1, _, _, _ => inter_subset_left
include h in
theorem seenLocus_pow : ∀ {i} (s : LevelModel F i) a q, levelSeenSet s (levelIdealPow hM a q) = levelSeenSet s a
  | 0, s, a, q => seenLocus_rationalIdealPow hM h s a q
  | _+1, _, _, _ => rfl
include h in
theorem mem_seenLocus_of_eqOn_logIdealNorm : ∀ {i} (s : LevelModel F i) (a b J J' : LevelIdeal F i) (x y : ℝ) w, w ∈ levelSeenSet s a → w ∈ levelSeenSet s b →
    x < levelLogNorm a w - levelLogNorm b w → levelLogNorm a w - levelLogNorm b w < y →
    (∀ w', x < levelLogNorm a w' - levelLogNorm b w' → levelLogNorm a w' - levelLogNorm b w' < y → levelLogNorm J w' = levelLogNorm J' w') → w ∈ levelSeenSet s J →
      w ∈ levelSeenSet s J'
  | 0, s, a, b, J, J', x, y, w, ha, hb, hx, hy, hJJ, hJ => mem_seenLocus_of_logNorm_eq_near h s a b J J' x y w ha hb hx hy hJJ hJ
  | _+1, _, _, _, _, _, _, _, w, _, _, _, _, _, _ => (w : PEmpty).elim
end LevelModels

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels

noncomputable def germOfNormSphere (F : EquivariantBoundaryVariety Λ K 0) (h : NormSphereGermAxioms F) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) : Desingularization.Patching.UniformizationData.{u} where
  L := LevelSpace F
  top := levelTopology F
  cpt := compactSpace_levelSpace h
  t2 := hausdorffSpace_levelSpace h
  pr := levelProjection
  pr_cont := continuous_restrictLevel
  LogFunctionIndex := LevelIdeal F
  lg := levelLogNorm
  lg_cont := continuous_logIdealNorm h
  lg_nonpos := logIdealNorm_nonpos hP hM
  one := levelIdealOne hM
  pi := levelBoundaryIdeal hM
  mul := levelIdealMul hM
  sup := levelIdealSup hM
  pow := levelIdealPow hM
  mu _ := PUnit.unit
  pull _ := PUnit.unit
  lg_one := logIdealNorm_one hP hM
  lg_pi := logIdealNorm_boundaryIdeal hP hM
  lg_mul := logIdealNorm_mul hP hM
  lg_sup := logIdealNorm_sup hP hM
  lg_pow := logIdealNorm_pow hP hM
  lg_pull _ w := (w : PEmpty).elim
  Str := LevelModel F
  str_ne := nonempty_stableIdeal hM
  idl := levelModelIdeal
  See := levelSeenSet
  see_open := isOpen_levelSeenSet
  see_sub := seenLocus_subset_unit hP hM
  see_idl := seenLocus_unit_subset_self hM h
  see_pi := seenLocus_unit_subset_boundaryIdeal hM h
  see_mu _ := empty_subset _
  crd := levelCoordinate
  crd_last _ := rfl
  crd_cast _ _ := rfl
  see_crd := seenLocus_unit_subset_coordIdeal hM
  see_trans := levelSeenSet_trans h
  see_mul := seenLocus_mul hM h
  see_sup := seenLocus_inter_subset_sup hM h
  see_pow := seenLocus_pow hM h
  see_loc := mem_seenLocus_of_eqOn_logIdealNorm h
  up _ := PUnit.unit
  idl_up _ := rfl
  see_up _ _ := fun w _ => (w : PEmpty).elim
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False

variable (F : EquivariantBoundaryVariety Λ K 0) (h : NormSphereGermAxioms F) (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)
@[simp] theorem normSphereGerm_level_zero : (germOfNormSphere F h hP hM).L 0 = NormSphere F := rfl
@[simp] theorem normSphereGerm_see_zero (s : StableModel F) (J : RationalIdeal F) :
    (germOfNormSphere F h hP hM).See (i := 0) s J = @interior (NormSphere F) (NormSphere.topology F) {w | IsMonomiallyBoundedAt s J.J w} := rfl
@[simp] theorem normSphereGerm_log_zero (J : RationalIdeal F) (w : NormSphere F) : (germOfNormSphere F h hP hM).lg (i := 0) J w = logNorm J w := rfl
@[simp] theorem normSphereGerm_eqv_zero (s t : StableModel F) :
    Desingularization.Patching.UniformizationData.equivLocus (G := germOfNormSphere F h hP hM) (i := 0) s t =
      @interior (NormSphere F) (NormSphere.topology F) {w | IsMonomiallyBoundedAt s t.1 w} ∩ @interior (NormSphere F) (NormSphere.topology F) {w | IsMonomiallyBoundedAt t s.1 w} := rfl
@[simp] theorem normSphereGerm_ideal_zero (s : StableModel F) : (germOfNormSphere F h hP hM).idl (i := 0) s = ⟨s.1, 1, s.2, le_rfl⟩ := rfl
@[simp] theorem normSphereGerm_one_zero : (germOfNormSphere F h hP hM).one 0 = ⟨unitIdeal, 1, isAdmissibleIdeal_unitIdeal hM, le_rfl⟩ := rfl
@[simp] theorem normSphereGerm_boundary_zero : (germOfNormSphere F h hP hM).pi 0 = ⟨F.π, 1, isAdmissibleIdeal_boundaryIdeal hM, le_rfl⟩ := rfl
end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
