import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.GermGluing
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
open Set

abbrev VariableIndex := ℕ ⊕ (ℕ × ℕ)
def variableBound : VariableIndex → ℝ
  | .inl _ => 1
  | .inr p => (p.2 : ℝ) + 1
def cubeVariables : ℕ → Finset VariableIndex
  | 0 => ∅
  | i+1 => insert (Sum.inl i) (cubeVariables i)

universe u
structure PointwiseModelSystem where
  L : Finset VariableIndex → Type u
  top : ∀ S, TopologicalSpace (L S)
  cpt : ∀ S, @CompactSpace (L S) (top S)
  t2 : ∀ S, @T2Space (L S) (top S)
  pr : ∀ {S T : Finset VariableIndex}, S ⊆ T → L T → L S
  pr_cont : ∀ {S T : Finset VariableIndex} (h : S ⊆ T), @Continuous _ _ (top T) (top S) (pr h)
  pr_refl : ∀ {S : Finset VariableIndex} (h : S ⊆ S) z, pr h z = z
  pr_pr : ∀ {R S T : Finset VariableIndex} (h : R ⊆ S) (h' : S ⊆ T) z, pr h (pr h' z) = pr (h.trans h') z
  LogFunctionIndex : Finset VariableIndex → Type u
  lg : ∀ {S : Finset VariableIndex}, LogFunctionIndex S → L S → ℝ
  lg_cont : ∀ {S : Finset VariableIndex} (J : LogFunctionIndex S), @Continuous _ _ (top S) _ (lg J)
  lg_nonpos : ∀ {S : Finset VariableIndex} (J : LogFunctionIndex S) w, lg J w ≤ 0
  one : ∀ S, LogFunctionIndex S
  pi : ∀ S, LogFunctionIndex S
  mul : ∀ {S : Finset VariableIndex}, LogFunctionIndex S → LogFunctionIndex S → LogFunctionIndex S
  sup : ∀ {S : Finset VariableIndex}, LogFunctionIndex S → LogFunctionIndex S → LogFunctionIndex S
  pow : ∀ {S : Finset VariableIndex}, LogFunctionIndex S → {q : ℚ // 0 < q} → LogFunctionIndex S
  mu : ∀ {S : Finset VariableIndex} (v : VariableIndex), v ∈ S → LogFunctionIndex S
  pull : ∀ {S T : Finset VariableIndex}, S ⊆ T → LogFunctionIndex S → LogFunctionIndex T
  lg_one : ∀ S w, lg (one S) w = 0
  lg_pi : ∀ S w, lg (pi S) w = -1
  lg_mul : ∀ {S : Finset VariableIndex} (a b : LogFunctionIndex S) w, lg (mul a b) w = lg a w + lg b w
  lg_sup : ∀ {S : Finset VariableIndex} (a b : LogFunctionIndex S) w, lg (sup a b) w = max (lg a w) (lg b w)
  lg_pow : ∀ {S : Finset VariableIndex} (a : LogFunctionIndex S) q w, lg (pow a q) w = (q.1 : ℝ) * lg a w
  lg_pull : ∀ {S T : Finset VariableIndex} (h : S ⊆ T) (a : LogFunctionIndex S) w, lg (pull h a) w = lg a (pr h w)
  lg_mu : ∀ {S T : Finset VariableIndex} (h : S ⊆ T) v (hv : v ∈ S) w, lg (mu v (h hv)) w = lg (mu v hv) (pr h w)
  Mod : Finset VariableIndex → Type u
  mod_ne : ∀ S, Nonempty (Mod S)
  idl : ∀ {S : Finset VariableIndex}, Mod S → LogFunctionIndex S
  PS : ∀ {S : Finset VariableIndex}, Mod S → LogFunctionIndex S → Set (L S)
  ps_sub : ∀ {S : Finset VariableIndex} (s : Mod S) J, PS s J ⊆ PS s (one S)
  ps_idl : ∀ {S : Finset VariableIndex} (s : Mod S), PS s (one S) ⊆ PS s (idl s)
  ps_pi : ∀ {S : Finset VariableIndex} (s : Mod S), PS s (one S) ⊆ PS s (pi S)
  ps_mu : ∀ {S : Finset VariableIndex} (s : Mod S) v (hv : v ∈ S), PS s (one S) ⊆ PS s (mu v hv)
  ps_trans : ∀ {S : Finset VariableIndex} (t s : Mod S) J, PS t (idl s) ∩ PS s J ⊆ PS t J
  ps_mul : ∀ {S : Finset VariableIndex} (s : Mod S) a b, PS s (mul a b) = PS s a ∩ PS s b
  ps_sup : ∀ {S : Finset VariableIndex} (s : Mod S) a b, PS s a ∩ PS s b ⊆ PS s (sup a b)
  ps_pow : ∀ {S : Finset VariableIndex} (s : Mod S) a q, PS s (pow a q) = PS s a
  ps_loc : ∀ {S : Finset VariableIndex} (s : Mod S) (a b J J' : LogFunctionIndex S) w, w ∈ PS s a → w ∈ PS s b →
    (∀ w', lg a w' - lg b w' = lg a w - lg b w → lg J w' = lg J' w') → w ∈ PS s J → w ∈ PS s J'
  up : ∀ {S T : Finset VariableIndex}, S ⊆ T → Mod S → Mod T
  idl_up : ∀ {S T : Finset VariableIndex} (h : S ⊆ T) (s : Mod S), idl (up h s) = pull h (idl s)
  ps_up : ∀ {S T : Finset VariableIndex} (h : S ⊆ T) (s : Mod S) J, pr h ⁻¹' PS s J ⊆ PS (up h s) (pull h J)
  Princ : Mod ∅ → LogFunctionIndex ∅ → LogFunctionIndex ∅ → ℚ → Prop
  Ext : Mod ∅ → Mod ∅ → LogFunctionIndex ∅ → LogFunctionIndex ∅ → ℚ → Prop
  Rho : ∀ {S : Finset VariableIndex}, Mod S → Mod S → L S → Prop

namespace PointwiseModelSystem
variable (G : PointwiseModelSystem)
instance instTopologicalSpaceL (S : Finset VariableIndex) : TopologicalSpace (G.L S) := G.top S
instance instCompactSpaceL (S : Finset VariableIndex) : CompactSpace (G.L S) := G.cpt S
instance instT2SpaceL (S : Finset VariableIndex) : T2Space (G.L S) := G.t2 S
variable {G}
def equivalenceLocus {S : Finset VariableIndex} (s t : G.Mod S) : Set (G.L S) := G.PS s (G.idl t) ∩ G.PS t (G.idl s)
def valueFiber (w : G.L ∅) : Set (G.L ∅) := {w' | ∀ J : G.LogFunctionIndex ∅, G.lg J w' = G.lg J w}
def toBase {S : Finset VariableIndex} (z : G.L S) : G.L ∅ := G.pr (Finset.empty_subset S) z
variable (G)
def GluingProperty : Prop := ∀ (S : Finset VariableIndex) (C : Set (G.L S)) (a b : G.LogFunctionIndex S) (x y : ℝ) (s t : G.Mod S), x < y →
  (∀ w ∈ C, G.lg a w - G.lg b w ≤ y → w ∈ G.PS s a ∩ G.PS s b) →
  (∀ w ∈ C, x ≤ G.lg a w - G.lg b w → w ∈ G.PS t a ∩ G.PS t b) →
  (∀ w ∈ C, x ≤ G.lg a w - G.lg b w → G.lg a w - G.lg b w ≤ y → w ∈ equivalenceLocus s t) →
  ∃ r : G.Mod S, (∀ w ∈ C, G.lg a w - G.lg b w ≤ y → w ∈ equivalenceLocus r s) ∧ ∀ w ∈ C, x ≤ G.lg a w - G.lg b w → w ∈ equivalenceLocus r t
def SlicingProperty : Prop := ∀ (S T : Finset VariableIndex) (h : S ⊆ T) (v : VariableIndex) (hv : v ∈ T), v ∉ S → (∀ x ∈ T, x ∈ S ∨ x = v) →
  ∀ (a b J : G.LogFunctionIndex S) (Ξ : G.Mod T) (s₁ s₂ : G.Mod S), ∃ r : G.Mod S, ∀ w : G.L S,
    -variableBound v < G.lg a w - G.lg b w → G.lg a w - G.lg b w < 0 →
    (∀ u, G.pr h u = w → G.lg (G.mu v hv) u = G.lg a w - G.lg b w →
      u ∈ G.PS Ξ (G.pull h a) ∧ u ∈ G.PS Ξ (G.pull h b) ∧ u ∈ G.PS Ξ (G.pull h J)) →
    w ∈ G.PS r J ∧ ∀ s, (s = s₁ ∨ s = s₂) → w ∈ G.PS s a → w ∈ G.PS s b →
      (∀ u, G.pr h u = w → G.lg (G.mu v hv) u = G.lg a w - G.lg b w → u ∈ equivalenceLocus Ξ (G.up h s)) → w ∈ equivalenceLocus r s
def RationalRankLE (D : ℕ) : Prop := ∀ (w : G.L ∅) (r : ℕ) (f : Fin r → G.LogFunctionIndex ∅ × G.LogFunctionIndex ∅),
  LinearIndependent ℚ (fun i => G.lg (f i).1 w - G.lg (f i).2 w) → r ≤ D
def LocallyCoversCube : Prop := ∀ (i : ℕ) (w : G.L ∅) (Ξ : G.Mod (cubeVariables i)) (J₀ : G.LogFunctionIndex ∅) (Q : Set (cubeVariables i → ℝ)) (B : ValuationSpaceTower.LogBox),
  IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0) →
  (∀ z : G.L (cubeVariables i), toBase z ∈ valueFiber w → (fun v : cubeVariables i => G.lg (G.mu v.1 v.2) z) ∈ Q →
     z ∈ interior (G.PS Ξ (G.one _))) →
  ∃ (U : Finset VariableIndex) (c : VariableIndex → ℝ) (W : G.Mod (cubeVariables i ∪ U)), (∀ u ∈ U, u.isRight ∧ -variableBound u < c u ∧ c u < 0) ∧
    ∀ z : G.L (cubeVariables i ∪ U), toBase z ∈ valueFiber w → (∀ u (hu : u ∈ U), G.lg (G.mu u (Finset.mem_union_right _ hu)) z = c u) →
      (∀ l (hl : Sum.inl l ∈ cubeVariables i), B.lo l ≤ G.lg (G.mu _ (Finset.mem_union_left U hl)) z ∧
         G.lg (G.mu _ (Finset.mem_union_left U hl)) z ≤ B.hi l) →
      z ∈ G.PS W (G.pull (Finset.empty_subset _) J₀) ∧
      ((fun v : cubeVariables i => G.lg (G.mu v.1 (Finset.mem_union_left U v.2)) z) ∈ Q →
         G.Rho (G.up Finset.subset_union_left Ξ) W z)
def ExistsExtensionToAddedVariable : Prop := ∀ (S : Finset VariableIndex) (t W : G.Mod S) (K₀ : Set (G.L S)), K₀ ⊆ G.PS t (G.one S) → (∀ z ∈ K₀, G.Rho t W z) →
  ∃ (v : VariableIndex) (α α₁ : ℝ) (X : G.Mod (insert v S)), v ∉ S ∧ -variableBound v < α ∧ α < α₁ ∧ α₁ < -1 ∧
    ∀ u : G.L (insert v S), let z := G.pr (Finset.subset_insert v S) u
      let l := G.lg (G.mu v (Finset.mem_insert_self v S)) u
      (z ∈ K₀ → α ≤ l → u ∈ G.PS X (G.pull (Finset.subset_insert v S) (G.idl t))) ∧
      (z ∈ G.PS t (G.one S) → -1 ≤ l → u ∈ equivalenceLocus X (G.up (Finset.subset_insert v S) t)) ∧
      (z ∈ K₀ → α ≤ l → l ≤ α₁ → u ∈ equivalenceLocus X (G.up (Finset.subset_insert v S) W))
def RefinesOnHighRankLocus : Prop := ∀ (S : Finset VariableIndex) (Z : G.Mod S) (Ψ : G.LogFunctionIndex S) (C : Set (G.L S)), C ⊆ G.PS Z Ψ →
  (∀ z ∈ C, ∃ a : Fin (S.card + 1) → G.LogFunctionIndex S, (∀ l, z ∈ G.PS Z (a l)) ∧ LinearIndependent ℚ fun l => G.lg (a l) z) →
  ∃ Z' : G.Mod S, C ⊆ interior (G.PS Z' Ψ) ∧ G.PS Z Ψ ⊆ equivalenceLocus Z' Z
end PointwiseModelSystem
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies
