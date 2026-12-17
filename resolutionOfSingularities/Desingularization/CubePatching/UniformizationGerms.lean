import Mathlib

namespace Desingularization.Patching
open Set

universe u
structure UniformizationData where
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

namespace UniformizationData
variable (G : UniformizationData)
instance instTopologicalSpaceL (i : ℕ) : TopologicalSpace (G.L i) := G.top i
instance instCompactSpaceL (i : ℕ) : CompactSpace (G.L i) := G.cpt i
instance instT2SpaceL (i : ℕ) : T2Space (G.L i) := G.t2 i

structure QFunction (i : ℕ) where
  num : G.LogFunctionIndex i
  den : G.LogFunctionIndex i
variable {G}
def QFunction.logAbs {i} (φ : G.QFunction i) (w : G.L i) : ℝ := G.lg φ.num w - G.lg φ.den w
def principalLocusQFunction {i} (s : G.Str i) (φ : G.QFunction i) : Set (G.L i) := G.See s φ.num ∩ G.See s φ.den
def equivLocus {i} (s t : G.Str i) : Set (G.L i) := G.See s (G.idl t) ∩ G.See t (G.idl s)
def sublevel {i} (K : Set (G.L i)) (φ : G.QFunction i) (a : ℝ) : Set (G.L i) := {w ∈ K | φ.logAbs w ≤ a}
def superlevel {i} (K : Set (G.L i)) (φ : G.QFunction i) (a : ℝ) : Set (G.L i) := {w ∈ K | a ≤ φ.logAbs w}
def levelClass {i} (w : G.L i) : Set (G.L i) := {w' | ∀ J : G.LogFunctionIndex i, G.lg J w' = G.lg J w}
def IsSaturated {i} (K : Set (G.L i)) : Prop := IsCompact K ∧ ∀ w ∈ K, levelClass w ⊆ K
def pullbackFromZero : (i : ℕ) → G.LogFunctionIndex 0 → G.LogFunctionIndex i
  | 0, J => J
  | i+1, J => G.pull (pullbackFromZero i J)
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
def CanGlue : Prop := ∀ i (K : Set (G.L i)) (φ : G.QFunction i) (b c : ℝ) (s t : G.Str i), IsCompact K → b < c →
  sublevel K φ c ⊆ principalLocusQFunction s φ → superlevel K φ b ⊆ principalLocusQFunction t φ → superlevel (sublevel K φ c) φ b ⊆ equivLocus s t →
  ∃ r : G.Str i, sublevel K φ c ⊆ equivLocus r s ∧ superlevel K φ b ⊆ equivLocus r t
def CanGlueStrong : Prop := ∀ (K : Set (G.L 0)) (φ : G.QFunction 0) (b c : ℝ) (s t : G.Str 0) (q : ℚ), IsCompact K → b < c →
  sublevel K φ c ⊆ principalLocusQFunction s φ → superlevel K φ b ⊆ principalLocusQFunction t φ → superlevel (sublevel K φ c) φ b ⊆ equivLocus s t →
  -(q:ℝ) < b → G.Princ s φ.num φ.den q →
  ∃ r : G.Str 0, sublevel K φ c ⊆ equivLocus r s ∧ superlevel K φ b ⊆ equivLocus r t ∧ G.Ext r s φ.num φ.den q
def SliceExtension : Prop := ∀ i (K C₁ C₂ : Set (G.L i)) (m : G.QFunction i) (J : G.LogFunctionIndex i) (Ξ : G.Str (i+1)) (s₁ s₂ : G.Str i),
  IsCompact K → IsCompact C₁ → IsCompact C₂ → C₁ ⊆ K → C₂ ⊆ K → (∀ w ∈ K, -1 < m.logAbs w ∧ m.logAbs w < 0) →
  (∀ u, G.pr i u ∈ K → G.lg (G.mu i) u = m.logAbs (G.pr i u) →
      u ∈ G.See Ξ (G.pull m.num) ∧ u ∈ G.See Ξ (G.pull m.den) ∧ u ∈ G.See Ξ (G.pull J)) →
  C₁ ⊆ principalLocusQFunction s₁ m → C₂ ⊆ principalLocusQFunction s₂ m →
  (∀ u, G.pr i u ∈ C₁ → G.lg (G.mu i) u = m.logAbs (G.pr i u) → u ∈ equivLocus Ξ (G.up s₁)) →
  (∀ u, G.pr i u ∈ C₂ → G.lg (G.mu i) u = m.logAbs (G.pr i u) → u ∈ equivLocus Ξ (G.up s₂)) →
  ∃ r : G.Str i, K ⊆ G.See r J ∧ C₁ ⊆ equivLocus r s₁ ∧ C₂ ⊆ equivLocus r s₂
variable {G}
def IsPrincipalizationOf {i} (s : G.Str i) (K : Set (G.L i)) (I : G.LogFunctionIndex i) (t : G.Str i) : Prop :=
  K ⊆ G.See t I ∧ K ⊆ G.See t (G.idl s) ∧ K ∩ G.See s I ⊆ G.See s (G.idl t)
variable (G)
def PrincipalizesFamily (i : ℕ) : Prop := ∀ (n : ℕ) (K₀ : Set (G.L i)) (K : Fin n → Set (G.L i)) (ψ : G.QFunction i) (a' a : ℝ)
  (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : Fin n → G.Str i), IsSaturated K₀ → (∀ l, IsSaturated (K l)) → a' < a →
  K₀ ⊆ principalLocusQFunction s₀ ψ → (∀ l, K l ⊆ principalLocusQFunction (s l) ψ) → (∀ l, sublevel (K l) ψ a ⊆ K₀ ∩ equivLocus (s l) s₀) →
  ∃ (t₀ : G.Str i) (t : Fin n → G.Str i), IsPrincipalizationOf s₀ K₀ I t₀ ∧
    ∀ l, IsPrincipalizationOf (s l) (K l) I (t l) ∧ sublevel (K l) ψ a' ⊆ equivLocus (t l) t₀
def HasLocalCharts : Prop := ∀ (w : G.L 0) (J : G.LogFunctionIndex 0), ∃ s : G.Str 0, levelClass w ⊆ G.See s J
def FillsCube (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturated K → HasWalls K k → ∀ w ∈ K, ∃ Ψ : G.LogFunctionIndex 0,
  ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
    cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (pullbackFromZero (i+1) J) ∩ G.See Ξ (pullbackFromZero (i+1) Ψ) →
    ∃ Ξ' : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See Ξ' (pullbackFromZero (i+1) J) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivLocus Ξ' Ξ
def ExtendsOverCube (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturated K → HasWalls K k → ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
  cubeBoundary K B (i+1) ⊆ G.See Ξ (pullbackFromZero (i+1) J) →
  ∃ Ξ' : G.Str (i+1), cube K B (i+1) ⊆ G.See Ξ' (pullbackFromZero (i+1) J) ∧ cubeBoundary K B (i+1) ⊆ equivLocus Ξ' Ξ
def CanJoin (i k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturated K → HasWalls K k → ∀ (B : LogBox) (ψ : G.QFunction 0) (x y : ℝ)
  (J : G.LogFunctionIndex 0) (s t : G.Str i), x < y →
  cube (sublevel K ψ y) B i ⊆ G.See s (pullbackFromZero i (G.mul J (G.mul ψ.num ψ.den))) →
  cube (superlevel K ψ x) B i ⊆ G.See t (pullbackFromZero i (G.mul J (G.mul ψ.num ψ.den))) →
  cubeBoundary (superlevel (sublevel K ψ y) ψ x) B i ⊆ equivLocus s t →
  ∃ (x' y' : ℝ) (r : G.Str i), x < x' ∧ x' < y' ∧ y' < y ∧
    cube (superlevel K ψ x) B i ⊆ G.See r (pullbackFromZero i (G.mul J (G.mul ψ.num ψ.den))) ∧
    cube (superlevel (sublevel K ψ x') ψ x) B i ⊆ equivLocus r s ∧ cube (superlevel K ψ y') B i ⊆ equivLocus r t ∧ cubeBoundary (superlevel K ψ x) B i ⊆ equivLocus r t
def ExistsPrincipalizingModel (k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturated K → HasWalls K k → ∀ J : G.LogFunctionIndex 0, ∃ s : G.Str 0, K ⊆ G.See s J
def ExistsPrincipalizingModelEquivOnSublevel (k : ℕ) : Prop := ∀ K : Set (G.L 0), IsSaturated K → HasWalls K k → ∀ (J : G.LogFunctionIndex 0) (ψ : G.QFunction 0) (a' a : ℝ)
  (s₀ : G.Str 0), a' < a → sublevel K ψ a ⊆ G.See s₀ J ∩ principalLocusQFunction s₀ ψ →
  (∃ s : G.Str 0, K ⊆ G.See s J ∧ sublevel K ψ a' ⊆ equivLocus s s₀) ∧
  ∀ q : ℚ, -(q:ℝ) < a' → G.Princ s₀ ψ.num ψ.den q →
    ∃ s : G.Str 0, K ⊆ G.See s J ∧ sublevel K ψ a' ⊆ equivLocus s s₀ ∧ G.Ext s s₀ ψ.num ψ.den q
def WallsEmptyAboveDim (D : ℕ) : Prop := ∀ (K : Set (G.L 0)) k, D ≤ k → HasWalls K k → K = ∅
def ExistsBump : Prop := ∀ (w : G.L 0) (N : Set (G.L 0)), IsOpen N → levelClass w ⊆ N →
  ∃ β : G.QFunction 0, (∀ w' ∈ levelClass w, β.logAbs w' < 0) ∧ ∀ w', β.logAbs w' ≤ 0 → w' ∈ N
def ExistsBumpFunction : Prop := G.ExistsBump
def JoinOfExtendsOverCube : Prop := G.CanGlue → G.SliceExtension → ∀ i k, G.ExtendsOverCube i (k+1) → G.CanJoin i k
def ExistsPrincipalizingModelOfCanJoin : Prop := G.CanGlue → G.CanGlueStrong → G.HasLocalCharts → G.PrincipalizesFamily 0 → ∀ k, G.CanJoin 0 k → G.ExistsPrincipalizingModel k ∧ G.ExistsPrincipalizingModelEquivOnSublevel k
def ExtendsOverCubeOfFillJoin : Prop := G.CanGlue → ∀ i k, G.PrincipalizesFamily (i+1) → G.FillsCube i k → G.CanJoin (i+1) k → G.ExtendsOverCube i k
def ExistsPrincipalizingModelOfFillsCube : Prop := G.CanGlue → G.CanGlueStrong → G.SliceExtension → ∀ D, G.WallsEmptyAboveDim D → G.HasLocalCharts → (∀ i, G.PrincipalizesFamily i) →
  (∀ i k, i + 1 ≤ k → G.FillsCube i k) → ∀ k, G.ExistsPrincipalizingModel k ∧ G.ExistsPrincipalizingModelEquivOnSublevel k
end UniformizationData
end Desingularization.Patching
