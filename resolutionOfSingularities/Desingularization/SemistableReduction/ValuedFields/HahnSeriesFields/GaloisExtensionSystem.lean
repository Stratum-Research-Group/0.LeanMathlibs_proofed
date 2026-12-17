import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.AlgebraicClosureMatroidImage
open Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields

structure GaloisExtensionSystem (k κ 𝒜 Y Ξ I : Type*) [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ) where
  res : 𝒜 →* (κ ≃ₐ[k] κ)
  xi : Y → Ξ
  L : Ξ → IntermediateField k κ
  Gp : Subgroup 𝒜
  mv : I × Bool → (Fin N → κ) → Y → Y
  xi_smul : ∀ (g : 𝒜) y, xi (g • y) = g • xi y
  L_smul : ∀ (g : 𝒜) x c, c ∈ L x → res g c ∈ L (g • x)
  L_fin : ∀ x, (AlgebraicIndependent.matroid k κ).IsRkFinite (L x)
  field_eq_invariants : ∀ (g : 𝒜) x, g • x = x → ∀ c ∈ L x, res g c = c
  Gp_normal : Gp.Normal
  Gp_res : ∀ g ∈ Gp, res g = 1
  Gp_xi : ∀ g ∈ Gp, ∀ x : Ξ, g • x = x
  Gp_trans : ∀ y y', xi y = xi y' → ∃ g ∈ Gp, g • y = y'
  trans : ∀ y y' : Y, ∃ g : 𝒜, g • y = y'
  lift : ∀ y (τ : κ ≃ₐ[k] κ), (∀ c ∈ L (xi y), τ c = c) → ∃ g : 𝒜, g • y = y ∧ res g = τ
  mv_smul : ∀ (g : 𝒜) l a y, AlgebraicIndependent (L (xi y)) a →
    g • mv l a y = mv l (fun j => res g (a j)) (g • y)
  legal_mv : ∀ l a y, AlgebraicIndependent (L (xi y)) a → AlgebraicIndependent (L (xi (mv l a y))) a
  L_mv : ∀ l a y, AlgebraicIndependent (L (xi y)) a →
    L (xi (mv l a y)) ≤ L (xi y) ⊔ IntermediateField.adjoin k (range a)
  mv_inv : ∀ i b a y, AlgebraicIndependent (L (xi y)) a → mv (i, !b) a (mv (i, b) a y) = y
  bound : ∀ (y₀ y : Y) (S : Set κ), (AlgebraicIndependent.matroid k κ).IsRkFinite S →
    (∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S, res g c = c) → g • y = y) →
    ∃ S' : Set κ, (AlgebraicIndependent.matroid (L (xi y₀)) κ).IsFlat S' ∧
      (AlgebraicIndependent.matroid (L (xi y₀)) κ).eRk S' ≤ n ∧
      ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S', res g c = c) → g • y = y

namespace GaloisExtensionSystem
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : GaloisExtensionSystem k κ 𝒜 Y Ξ I N n)

def IsAdmissible (y : Y) (a : Fin N → κ) : Prop := AlgebraicIndependent (S.L (S.xi y)) a

structure Representation (i₀ : I) (j₀ : Fin N) where
  rho : κ → Y → Y
  rho_mv : ∀ y a, S.IsAdmissible y a → S.mv (i₀, true) a y = rho (a j₀) y
  rho_xi : ∀ s y, S.xi (rho s y) = S.xi y
  rho_zero : ∀ y, rho 0 y = y
  rho_add : ∀ s t y, rho (s + t) y = rho s (rho t y)
  rho_smul : ∀ (g : 𝒜) s y, g • rho s y = rho (S.res g s) (g • y)
  rho_ne : ∃ s y, rho s y ≠ y

def Stabilizer (_S : GaloisExtensionSystem k κ 𝒜 Y Ξ I N n) (y₀ : Y) : Type _ := MulAction.stabilizer 𝒜 y₀

instance instGroupStab (y₀ : Y) : Group (S.Stabilizer y₀) :=
  inferInstanceAs (Group (MulAction.stabilizer 𝒜 y₀))

def Stabilizer.val {S : GaloisExtensionSystem k κ 𝒜 Y Ξ I N n} {y₀ : Y} (g : S.Stabilizer y₀) : 𝒜 :=
  (show MulAction.stabilizer 𝒜 y₀ from g).1

instance instMulActionStab (y₀ : Y) : MulAction (S.Stabilizer y₀) κ where
  smul g c := S.res g.val c
  one_smul c := by
    change S.res 1 c = c
    simp
  mul_smul a b c := by
    change S.res (a.val * b.val) c = S.res a.val (S.res b.val c)
    simp

def fiber (y₀ : Y) : Type _ := {y : Y // S.xi y = S.xi y₀}

instance instMulActionStabFib (y₀ : Y) : MulAction (S.Stabilizer y₀) (S.fiber y₀) where
  smul g y := ⟨g.val • y.1, by
    have h : g.val • y₀ = y₀ := (show MulAction.stabilizer 𝒜 y₀ from g).2
    rw [S.xi_smul, y.2, ← S.xi_smul, h]⟩
  one_smul y := Subtype.ext (one_smul 𝒜 y.1)
  mul_smul a b y := Subtype.ext (mul_smul a.val b.val y.1)

def baseGroup (y₀ : Y) : Subgroup (Equiv.Perm (S.fiber y₀)) where
  carrier := {γ | (∀ g ∈ S.Gp, ∀ y y' : S.fiber y₀, y'.1 = g • y.1 → (γ y').1 = g • (γ y).1) ∧
    ∃ T : Set κ, (AlgebraicIndependent.matroid k κ).IsRkFinite T ∧
      ∀ g : S.Stabilizer y₀, (∀ c ∈ T, g • c = c) → ∀ y, γ (g • y) = g • γ y}
  one_mem' := ⟨fun _ _ _ _ h => h, ∅, Matroid.isRkFinite_of_finite _ finite_empty, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, T, fT, hT⟩ ⟨hb, U, fU, hU⟩
    refine ⟨fun g hg y y' h => ha g hg _ _ (hb g hg y y' h), T ∪ U, fT.union fU, fun g hg y => ?_⟩
    rw [Equiv.Perm.mul_apply, hU g (fun c hc => hg c (Or.inr hc)),
      hT g (fun c hc => hg c (Or.inl hc)), Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro a ⟨ha, T, fT, hT⟩
    refine ⟨fun g hg y y' h => ?_, T, fT, fun g hg y => ?_⟩
    · let z : S.fiber y₀ := ⟨g • (a⁻¹ y).1, by rw [S.xi_smul, S.Gp_xi g hg, (a⁻¹ y).2]⟩
      have h1 := ha g hg (a⁻¹ y) z rfl
      have h2 : a z = y' := Subtype.ext (by rw [h1, h]; simp)
      have h3 : a⁻¹ y' = z := by rw [← h2]; simp
      rw [h3]
    · apply a.injective
      rw [hT g hg]
      simp

instance instMulDistribMulActionStabilizerBaseGroup (y₀ : Y) :
    MulDistribMulAction (S.Stabilizer y₀) (S.baseGroup y₀) where
  smul g γ := ⟨MulAction.toPerm g * (γ : Equiv.Perm (S.fiber y₀)) * (MulAction.toPerm g)⁻¹, by
    obtain ⟨γ, hγ, T, fT, hT⟩ := γ
    refine ⟨fun h hh y y' e => ?_, S.res g.val '' T, ?_, fun h hh y => ?_⟩
    · have h1 := hγ (g.val⁻¹ * h * g.val) (by simpa using S.Gp_normal.conj_mem h hh g.val⁻¹)
        (g⁻¹ • y) (g⁻¹ • y') (by
          change g.val⁻¹ • y'.1 = (g.val⁻¹ * h * g.val) • g.val⁻¹ • y.1
          rw [e]; simp [mul_smul])
      change g.val • (γ (g⁻¹ • y')).1 = h • g.val • (γ (g⁻¹ • y)).1
      rw [h1]; simp [mul_smul]
    · rw [← Matroid.eRk_lt_top_iff] at fT ⊢
      exact (AlgebraicMatroid.eRk_image (S.res g.val).toAlgHom (S.res g.val).injective T).trans_lt fT
    · have h1 := hT (g⁻¹ * h * g) (fun c hc => by
        have h2 : h • g • c = g • c := hh _ ⟨c, hc, rfl⟩
        rw [mul_smul, mul_smul, h2, inv_smul_smul]) (g⁻¹ • y)
      change g • γ (g⁻¹ • h • y) = h • g • γ (g⁻¹ • y)
      simp only [mul_smul, smul_inv_smul] at h1
      rw [h1, smul_inv_smul]⟩
  one_smul γ := Subtype.ext (Equiv.ext fun y => by
    change (1 : S.Stabilizer y₀) • γ.1 ((1 : S.Stabilizer y₀)⁻¹ • y) = γ.1 y
    simp)
  mul_smul a b γ := Subtype.ext (Equiv.ext fun y => by
    change (a * b) • γ.1 ((a * b)⁻¹ • y) = a • b • γ.1 (b⁻¹ • a⁻¹ • y)
    simp [mul_smul])
  smul_mul a γ δ := Subtype.ext (Equiv.ext fun y => by
    change a • γ.1 (δ.1 (a⁻¹ • y)) = a • γ.1 (a⁻¹ • a • δ.1 (a⁻¹ • y))
    simp)
  smul_one a := Subtype.ext (Equiv.ext fun y => by
    change a • a⁻¹ • y = y
    simp)

end GaloisExtensionSystem

end Desingularization.SemistableReduction.RegularModels.GeometricFields
