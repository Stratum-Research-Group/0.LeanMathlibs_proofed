import Mathlib
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
open Set

universe u
structure ValuationSpaceTower where
  L : ℕ → Type u
  top : ∀ i, TopologicalSpace (L i)
  cpt : ∀ i, @CompactSpace (L i) (top i)
  t2 : ∀ i, @T2Space (L i) (top i)
  pr : ∀ i, L (i+1) → L i
  pr_cont : ∀ i, @Continuous _ _ (top (i+1)) (top i) (pr i)
  LogFunctionIndex : ℕ → Type u
  lg : ∀ {i}, LogFunctionIndex i → L i → ℝ
  lg_cont : ∀ {i} (J : LogFunctionIndex i), @Continuous _ _ (top i) _ (lg J)
  lg_nonpos : ∀ {i} (J : LogFunctionIndex i) w, lg J w ≤ 0
  one : ∀ i, LogFunctionIndex i
  pi : ∀ i, LogFunctionIndex i
  mul : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  sup : ∀ {i}, LogFunctionIndex i → LogFunctionIndex i → LogFunctionIndex i
  pow : ∀ {i}, LogFunctionIndex i → {q : ℚ // 0 < q} → LogFunctionIndex i
  mu : ∀ i, LogFunctionIndex (i+1)
  pull : ∀ {i}, LogFunctionIndex i → LogFunctionIndex (i+1)
  lg_one : ∀ i w, lg (one i) w = 0
  lg_pi : ∀ i w, lg (pi i) w = -1
  lg_mul : ∀ {i} (a b : LogFunctionIndex i) w, lg (mul a b) w = lg a w + lg b w
  lg_sup : ∀ {i} (a b : LogFunctionIndex i) w, lg (sup a b) w = max (lg a w) (lg b w)
  lg_pow : ∀ {i} (a : LogFunctionIndex i) q w, lg (pow a q) w = (q.1 : ℝ) * lg a w
  lg_pull : ∀ {i} (a : LogFunctionIndex i) w, lg (pull a) w = lg a (pr i w)
  Str : ℕ → Type u
  str_ne : ∀ i, Nonempty (Str i)
  idl : ∀ {i}, Str i → LogFunctionIndex i
  See : ∀ {i}, Str i → LogFunctionIndex i → Set (L i)
  see_open : ∀ {i} (s : Str i) J, @IsOpen _ (top i) (See s J)
  see_sub : ∀ {i} (s : Str i) J, See s J ⊆ See s (one i)
  see_idl : ∀ {i} (s : Str i), See s (one i) ⊆ See s (idl s)
  see_pi : ∀ {i} (s : Str i), See s (one i) ⊆ See s (pi i)
  see_mu : ∀ {i} (s : Str (i+1)), See s (one (i+1)) ⊆ See s (mu i)
  crd : ∀ i, Fin i → LogFunctionIndex i
  crd_last : ∀ i, crd (i+1) (Fin.last i) = mu i
  crd_cast : ∀ i (l : Fin i), crd (i+1) l.castSucc = pull (crd i l)
  see_crd : ∀ {i} (s : Str i) l, See s (one i) ⊆ See s (crd i l)
  see_trans : ∀ {i} (t s : Str i) J, See t (idl s) ∩ See s J ⊆ See t J
  see_mul : ∀ {i} (s : Str i) a b, See s (mul a b) = See s a ∩ See s b
  see_sup : ∀ {i} (s : Str i) a b, See s a ∩ See s b ⊆ See s (sup a b)
  see_pow : ∀ {i} (s : Str i) a q, See s (pow a q) = See s a
  see_loc : ∀ {i} (s : Str i) (a b J J' : LogFunctionIndex i) (x y : ℝ) w, w ∈ See s a → w ∈ See s b →
    x < lg a w - lg b w → lg a w - lg b w < y →
    (∀ w', x < lg a w' - lg b w' → lg a w' - lg b w' < y → lg J w' = lg J' w') → w ∈ See s J → w ∈ See s J'
  up : ∀ {i}, Str i → Str (i+1)
  idl_up : ∀ {i} (s : Str i), idl (up s) = pull (idl s)
  see_up : ∀ {i} (s : Str i) J, pr i ⁻¹' See s J ⊆ See (up s) (pull J)
  Princ : Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop
  Ext : Str 0 → Str 0 → LogFunctionIndex 0 → LogFunctionIndex 0 → ℚ → Prop

namespace ValuationSpaceTower
variable (G : ValuationSpaceTower)
instance instTopologicalSpaceL (i : ℕ) : TopologicalSpace (G.L i) := G.top i
instance instCompactSpaceL (i : ℕ) : CompactSpace (G.L i) := G.cpt i
instance instT2SpaceL (i : ℕ) : T2Space (G.L i) := G.t2 i

structure QFunction (i : ℕ) where
  num : G.LogFunctionIndex i
  den : G.LogFunctionIndex i
variable {G}
def QFunction.logAbs {i} (φ : G.QFunction i) (w : G.L i) : ℝ := G.lg φ.num w - G.lg φ.den w
def seeingLocusOfQFunction {i} (s : G.Str i) (φ : G.QFunction i) : Set (G.L i) := G.See s φ.num ∩ G.See s φ.den
def equivalenceLocus {i} (s t : G.Str i) : Set (G.L i) := G.See s (G.idl t) ∩ G.See t (G.idl s)
def sublevelSet {i} (K : Set (G.L i)) (φ : G.QFunction i) (a : ℝ) : Set (G.L i) := {w ∈ K | φ.logAbs w ≤ a}
def superlevelSet {i} (K : Set (G.L i)) (φ : G.QFunction i) (a : ℝ) : Set (G.L i) := {w ∈ K | a ≤ φ.logAbs w}
def levelClass {i} (w : G.L i) : Set (G.L i) := {w' | ∀ J : G.LogFunctionIndex i, G.lg J w' = G.lg J w}
def IsSaturatedCompact {i} (K : Set (G.L i)) : Prop := IsCompact K ∧ ∀ w ∈ K, levelClass w ⊆ K
def pullbackToLevel : (i : ℕ) → G.LogFunctionIndex 0 → G.LogFunctionIndex i
  | 0, J => J
  | i+1, J => G.pull (pullbackToLevel i J)
structure LogBox where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  h : ∀ l, -1 < lo l ∧ lo l < hi l ∧ hi l < 0
def cube (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => K
  | i+1 => {w | G.pr i w ∈ cube K B i ∧ B.lo i ≤ G.lg (G.mu i) w ∧ G.lg (G.mu i) w ≤ B.hi i}
def cubeBoundary (K : Set (G.L 0)) (B : LogBox) : (i : ℕ) → Set (G.L i)
  | 0 => ∅
  | i+1 => {w ∈ cube K B (i+1) | G.pr i w ∈ cubeBoundary K B i ∨ G.lg (G.mu i) w = B.lo i ∨ G.lg (G.mu i) w = B.hi i}
def HasWalls (K : Set (G.L 0)) (k : ℕ) : Prop :=
  ∃ (φ : Fin k → G.QFunction 0) (c : Fin k → ℝ), (∀ l, ∀ w ∈ K, (φ l).logAbs w = c l) ∧
    LinearIndependent ℚ (Fin.cons (1:ℝ) c : Fin (k+1) → ℝ)
variable (G)
def GluingProperty : Prop := ∀ i (K : Set (G.L i)) (φ : G.QFunction i) (b c : ℝ) (s t : G.Str i), IsCompact K → b < c →
  sublevelSet K φ c ⊆ seeingLocusOfQFunction s φ → superlevelSet K φ b ⊆ seeingLocusOfQFunction t φ → superlevelSet (sublevelSet K φ c) φ b ⊆ equivalenceLocus s t →
  ∃ r : G.Str i, sublevelSet K φ c ⊆ equivalenceLocus r s ∧ superlevelSet K φ b ⊆ equivalenceLocus r t
def StrongGluingProperty : Prop := ∀ (K : Set (G.L 0)) (φ : G.QFunction 0) (b c : ℝ) (s t : G.Str 0) (q : ℚ), IsCompact K → b < c →
  sublevelSet K φ c ⊆ seeingLocusOfQFunction s φ → superlevelSet K φ b ⊆ seeingLocusOfQFunction t φ → superlevelSet (sublevelSet K φ c) φ b ⊆ equivalenceLocus s t →
  -(q:ℝ) < b → G.Princ s φ.num φ.den q →
  ∃ r : G.Str 0, sublevelSet K φ c ⊆ equivalenceLocus r s ∧ superlevelSet K φ b ⊆ equivalenceLocus r t ∧ G.Ext r s φ.num φ.den q
def SlicingProperty : Prop := ∀ i (K C₁ C₂ : Set (G.L i)) (m : G.QFunction i) (J : G.LogFunctionIndex i) (Ξ : G.Str (i+1)) (s₁ s₂ : G.Str i),
  IsCompact K → IsCompact C₁ → IsCompact C₂ → C₁ ⊆ K → C₂ ⊆ K → (∀ w ∈ K, -1 < m.logAbs w ∧ m.logAbs w < 0) →
  (∀ u, G.pr i u ∈ K → G.lg (G.mu i) u = m.logAbs (G.pr i u) →
      u ∈ G.See Ξ (G.pull m.num) ∧ u ∈ G.See Ξ (G.pull m.den) ∧ u ∈ G.See Ξ (G.pull J)) →
  C₁ ⊆ seeingLocusOfQFunction s₁ m → C₂ ⊆ seeingLocusOfQFunction s₂ m →
  (∀ u, G.pr i u ∈ C₁ → G.lg (G.mu i) u = m.logAbs (G.pr i u) → u ∈ equivalenceLocus Ξ (G.up s₁)) →
  (∀ u, G.pr i u ∈ C₂ → G.lg (G.mu i) u = m.logAbs (G.pr i u) → u ∈ equivalenceLocus Ξ (G.up s₂)) →
  ∃ r : G.Str i, K ⊆ G.See r J ∧ C₁ ⊆ equivalenceLocus r s₁ ∧ C₂ ⊆ equivalenceLocus r s₂
variable {G}
def IsDominatingSeeingOn {i} (s : G.Str i) (K : Set (G.L i)) (I : G.LogFunctionIndex i) (t : G.Str i) : Prop :=
  K ⊆ G.See t I ∧ K ⊆ G.See t (G.idl s) ∧ K ∩ G.See s I ⊆ G.See s (G.idl t)
variable (G)
def HasCompatibleDominations (i : ℕ) : Prop := ∀ (n : ℕ) (K₀ : Set (G.L i)) (K : Fin n → Set (G.L i)) (ψ : G.QFunction i) (a' a : ℝ)
  (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : Fin n → G.Str i), IsSaturatedCompact K₀ → (∀ l, IsSaturatedCompact (K l)) → a' < a →
  K₀ ⊆ seeingLocusOfQFunction s₀ ψ → (∀ l, K l ⊆ seeingLocusOfQFunction (s l) ψ) → (∀ l, sublevelSet (K l) ψ a ⊆ K₀ ∩ equivalenceLocus (s l) s₀) →
  ∃ (t₀ : G.Str i) (t : Fin n → G.Str i), IsDominatingSeeingOn s₀ K₀ I t₀ ∧
    ∀ l, IsDominatingSeeingOn (s l) (K l) I (t l) ∧ sublevelSet (K l) ψ a' ⊆ equivalenceLocus (t l) t₀
def HasLocalCharts : Prop := ∀ (w : G.L 0) (J : G.LogFunctionIndex 0), ∃ s : G.Str 0, levelClass w ⊆ G.See s J
def FillsCubeNearClass (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturatedCompact K → HasWalls K k → ∀ w ∈ K, ∃ Ψ : G.LogFunctionIndex 0,
  ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
    cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (pullbackToLevel (i+1) J) ∩ G.See Ξ (pullbackToLevel (i+1) Ψ) →
    ∃ Ξ' : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See Ξ' (pullbackToLevel (i+1) J) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivalenceLocus Ξ' Ξ
def ExtendsFromCubeBoundary (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturatedCompact K → HasWalls K k → ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
  cubeBoundary K B (i+1) ⊆ G.See Ξ (pullbackToLevel (i+1) J) →
  ∃ Ξ' : G.Str (i+1), cube K B (i+1) ⊆ G.See Ξ' (pullbackToLevel (i+1) J) ∧ cubeBoundary K B (i+1) ⊆ equivalenceLocus Ξ' Ξ
def JoinsAcrossWall (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturatedCompact K → HasWalls K k → ∀ (B : LogBox) (ψ : G.QFunction 0) (x y : ℝ)
  (J : G.LogFunctionIndex 0) (s t : G.Str i), x < y →
  cube (sublevelSet K ψ y) B i ⊆ G.See s (pullbackToLevel i (G.mul J (G.mul ψ.num ψ.den))) →
  cube (superlevelSet K ψ x) B i ⊆ G.See t (pullbackToLevel i (G.mul J (G.mul ψ.num ψ.den))) →
  cubeBoundary (superlevelSet (sublevelSet K ψ y) ψ x) B i ⊆ equivalenceLocus s t →
  ∃ (x' y' : ℝ) (r : G.Str i), x < x' ∧ x' < y' ∧ y' < y ∧
    cube (superlevelSet K ψ x) B i ⊆ G.See r (pullbackToLevel i (G.mul J (G.mul ψ.num ψ.den))) ∧
    cube (superlevelSet (sublevelSet K ψ x') ψ x) B i ⊆ equivalenceLocus r s ∧ cube (superlevelSet K ψ y') B i ⊆ equivalenceLocus r t ∧ cubeBoundary (superlevelSet K ψ x) B i ⊆ equivalenceLocus r t
def ExistsSeeingStructure (k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturatedCompact K → HasWalls K k → ∀ J : G.LogFunctionIndex 0, ∃ s : G.Str 0, K ⊆ G.See s J
def ExistsSeeingStructureRelative (k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturatedCompact K → HasWalls K k → ∀ (J : G.LogFunctionIndex 0) (ψ : G.QFunction 0) (a' a : ℝ)
  (s₀ : G.Str 0), a' < a → sublevelSet K ψ a ⊆ G.See s₀ J ∩ seeingLocusOfQFunction s₀ ψ →
  (∃ s : G.Str 0, K ⊆ G.See s J ∧ sublevelSet K ψ a' ⊆ equivalenceLocus s s₀) ∧
  ∀ q : ℚ, -(q:ℝ) < a' → G.Princ s₀ ψ.num ψ.den q →
    ∃ s : G.Str 0, K ⊆ G.See s J ∧ sublevelSet K ψ a' ⊆ equivalenceLocus s s₀ ∧ G.Ext s s₀ ψ.num ψ.den q
def EmptyOfWallsGe (D : ℕ) : Prop := ∀ (K : Set (G.L 0)) k, D ≤ k → HasWalls K k → K = ∅
def HasLocalBumpFunctions : Prop := ∀ (w : G.L 0) (N : Set (G.L 0)), IsOpen N → levelClass w ⊆ N →
  ∃ β : G.QFunction 0, (∀ w' ∈ levelClass w, β.logAbs w' < 0) ∧ ∀ w', β.logAbs w' ≤ 0 → w' ∈ N
def BumpFunctionsExist : Prop := G.HasLocalBumpFunctions
def JoiningFollowsFromCubeExtension : Prop := G.GluingProperty → G.SlicingProperty → ∀ i k, G.ExtendsFromCubeBoundary i (k+1) → G.JoinsAcrossWall i k
def SeeingFollowsFromJoining : Prop := G.GluingProperty → G.StrongGluingProperty → G.HasLocalCharts → G.HasCompatibleDominations 0 → ∀ k, G.JoinsAcrossWall 0 k → G.ExistsSeeingStructure k ∧ G.ExistsSeeingStructureRelative k
def CubeExtensionFollows : Prop := G.GluingProperty → ∀ i k, G.HasCompatibleDominations (i+1) → G.FillsCubeNearClass i k → G.JoinsAcrossWall (i+1) k → G.ExtendsFromCubeBoundary i k
def SeeingFollowsFromGeometricInputs : Prop := G.GluingProperty → G.StrongGluingProperty → G.SlicingProperty → ∀ D, G.EmptyOfWallsGe D → G.HasLocalCharts → (∀ i, G.HasCompatibleDominations i) →
  (∀ i k, i + 1 ≤ k → G.FillsCubeNearClass i k) → ∀ k, G.ExistsSeeingStructure k ∧ G.ExistsSeeingStructureRelative k
end ValuationSpaceTower
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
