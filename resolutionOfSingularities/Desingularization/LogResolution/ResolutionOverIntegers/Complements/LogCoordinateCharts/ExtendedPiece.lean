import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueThroughExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {ι : Type*} [AddMonoid ι]

theorem mul_mem_iSup_of_mul_mem (Q : ι → Submodule k L) (hQ : ∀ m m' x y, x ∈ Q m → y ∈ Q m' → x * y ∈ Q (m + m'))
    {x y : L} (hx : x ∈ ⨆ m, Q m) (hy : y ∈ ⨆ m, Q m) : x * y ∈ ⨆ m, Q m := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ m, Q m) hx (fun m x hx => ?_)
    (by simp) (fun x₁ x₂ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
  exact Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ m, Q m) hy
    (fun m' y hy => Submodule.mem_iSup_of_mem _ (hQ _ _ _ _ hx hy)) (by simp)
    (fun y₁ y₂ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' (j + 1)) (T : K')

def extendedPiece (w : Fin (j + 1) → ℤ) : Submodule k K' :=
  (G.pc (Fin.init w)).map ((LinearMap.mulRight k (T ^ w (Fin.last j))).comp
    (IsScalarTower.toAlgHom k K K').toLinearMap)

theorem mem_extendedPiece {w : Fin (j + 1) → ℤ} {z : K'} :
    z ∈ extendedPiece G T w ↔ ∃ h ∈ G.pc (Fin.init w), algebraMap K K' h * T ^ w (Fin.last j) = z := by
  simp [extendedPiece]

theorem snoc_init_add_smul_snoc_eq (w : Fin (j + 1) → ℤ) :
    (Fin.snoc (α := fun _ => ℤ) (Fin.init w) 0 : Fin (j + 1) → ℤ) +
      w (Fin.last j) • (Fin.snoc (α := fun _ => ℤ) (0 : Fin j → ℤ) 1 : Fin (j + 1) → ℤ) = w := by
  ext i
  refine Fin.lastCases ?_ (fun b => ?_) i <;> simp [Fin.init]

variable (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
  (hT : T ∈ G'.pc (Fin.snoc 0 1)) (hT0 : T ≠ 0)
include hK hT

theorem extendedPiece_le_piece (w : Fin (j + 1) → ℤ) : extendedPiece G T w ≤ G'.pc w := by
  intro z hz
  obtain ⟨h, hh, rfl⟩ := (mem_extendedPiece G T).1 hz
  have key := G'.mul _ _ _ _ (hK _ _ hh) (zpow_mem_piece G' hT (w (Fin.last j)))
  rwa [snoc_init_add_smul_snoc_eq] at key

omit hK hT in
theorem mul_mem_extendedPiece (hT0 : T ≠ 0) (w w' : Fin (j + 1) → ℤ) (x y : K') (hx : x ∈ extendedPiece G T w) (hy : y ∈ extendedPiece G T w') :
    x * y ∈ extendedPiece G T (w + w') := by
  obtain ⟨h, hh, rfl⟩ := (mem_extendedPiece G T).1 hx
  obtain ⟨h', hh', rfl⟩ := (mem_extendedPiece G T).1 hy
  refine (mem_extendedPiece G T).2 ⟨h * h', ?_, ?_⟩
  · have key := G.mul _ _ _ _ hh hh'
    convert key using 2
    ext i
    simp [Fin.init]
  · simp only [Pi.add_apply, zpow_add₀ hT0, map_mul]
    ring

omit hK hT in
theorem algebraMap_mem_iSup_extendedPiece {x : K} (hx : x ∈ ⨆ l, G.pc l) : algebraMap K K' x ∈ ⨆ w, extendedPiece G T w := by
  refine Submodule.iSup_induction _ (motive := fun x => algebraMap K K' x ∈ ⨆ w, extendedPiece G T w) hx
    (fun l x hx => ?_) (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  refine Submodule.mem_iSup_of_mem (Fin.snoc (α := fun _ => ℤ) l 0) ((mem_extendedPiece G T).2 ⟨x, ?_, ?_⟩)
  · simpa [Fin.init] using hx
  · simp

omit hK hT in
theorem T_mem_iSup_extendedPiece : T ∈ ⨆ w, extendedPiece G T w :=
  Submodule.mem_iSup_of_mem (Fin.snoc (α := fun _ => ℤ) 0 1)
    ((mem_extendedPiece G T).2 ⟨1, by simpa [Fin.init] using G.one, by simp⟩)

omit hK hT in
theorem mul_mem_iSup_piece {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) : x * y ∈ ⨆ l, G.pc l :=
  mul_mem_iSup_of_mul_mem G.pc (fun m m' x y hx hy => G.mul m m' x y hx hy) hx hy

omit hK hT in
theorem exists_mul_aeval_mem_iSup_extendedPiece (hT0 : T ≠ 0) (p : K[X]) :
    ∃ d ∈ ⨆ l, G.pc l, d ≠ 0 ∧ algebraMap K K' d * aeval T p ∈ ⨆ w, extendedPiece G T w := by
  have hmul := fun {x y : K'} (hx : x ∈ ⨆ w, extendedPiece G T w) (hy : y ∈ ⨆ w, extendedPiece G T w) =>
    mul_mem_iSup_of_mul_mem (extendedPiece G T) (mul_mem_extendedPiece G T hT0) hx hy
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac c
    refine ⟨b, hb, hb0, ?_⟩
    rw [aeval_C, ← map_mul, mul_div_cancel₀ _ hb0]
    exact algebraMap_mem_iSup_extendedPiece G T ha
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hp
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hq
    refine ⟨d₁ * d₂, mul_mem_iSup_piece G hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have e : algebraMap K K' (d₁ * d₂) * aeval T (p + q) =
        algebraMap K K' d₂ * (algebraMap K K' d₁ * aeval T p) +
          algebraMap K K' d₁ * (algebraMap K K' d₂ * aeval T q) := by
      simp only [map_mul, map_add]
      ring
    rw [e]
    exact Submodule.add_mem _ (hmul (algebraMap_mem_iSup_extendedPiece G T hd₂) h₁) (hmul (algebraMap_mem_iSup_extendedPiece G T hd₁) h₂)
  | monomial n c ih =>
    obtain ⟨d, hd, hd0, h⟩ := ih
    refine ⟨d, hd, hd0, ?_⟩
    have e : algebraMap K K' d * aeval T (C c * X ^ (n + 1)) =
        (algebraMap K K' d * aeval T (C c * X ^ n)) * T := by
      simp only [map_mul, map_pow, aeval_X, aeval_C]
      ring
    rw [e]
    exact hmul h (T_mem_iSup_extendedPiece G T)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
