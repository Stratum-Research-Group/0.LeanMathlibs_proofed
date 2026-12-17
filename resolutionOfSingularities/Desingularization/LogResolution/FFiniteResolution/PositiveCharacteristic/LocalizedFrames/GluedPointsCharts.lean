import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedPointsPrincipal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A : LocalizedFrame k}

theorem mem_interior_of_near (P : A.Point → Prop) (S : Set (NormalizedTube A)) (hPS : ∀ u : NormalizedTube A, P u.1 → u ∈ S) (u : NormalizedTube A)
    (h : IsEventuallyOnNormalizedTube A.F P u.1) : u ∈ interior S :=
  interior_mono (fun z hz => hPS z hz) ((near_iff_mem_interior P u).1 h)

theorem near_of_mem_interior (P : A.Point → Prop) (S : Set (NormalizedTube A)) (hSP : ∀ u ∈ S, P u.1) (u : NormalizedTube A)
    (h : u ∈ interior S) : IsEventuallyOnNormalizedTube A.F P u.1 :=
  (near_iff_mem_interior P u).2 (interior_mono (fun z hz => hSP z hz) h)

theorem log_sub_le_mul_iff_logNorm_sub_le (L : CommutativeAlgebraHypotheses k) (a b : StableRationalIdeal A) (w : NormalizedTube A) (y : ℝ) :
    A.logIdealNorm (powIdeal a.1.1 b.1.2) w.1 - A.logIdealNorm (powIdeal b.1.1 a.1.2) w.1 ≤ y * ((a.1.2 * b.1.2 : ℕ) : ℝ) ↔
      logNorm a w - logNorm b w ≤ y := by
  rw [logNorm_sub_le_iff L]
  exact log_sub_log_le_iff (idealNorm_powIdeal_pos L a _ w) (idealNorm_powIdeal_pos L b _ w)

theorem linearIndependent_log_of_logNorm {r : ℕ} (a : Fin r → StableRationalIdeal A) (w : NormalizedTube A) (h : LinearIndependent ℚ fun l => logNorm (a l) w) :
    LinearIndependent ℚ fun l => A.logIdealNorm (a l).1.1 w.1 := by
  have hs := linearIndependent_natCast_mul (fun l => (a l).1.2) (fun l => (a l).2.2) h
  convert hs using 1
  funext l
  have := stableRationalIdeal_exponent_pos (a l)
  unfold logNorm
  field_simp
end

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem strictDecrease_gluedPoints (h5 : StrictDecreaseOfSmallerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hs : ∀ S, (Y.A S).ResolvedForSmaller m S.card) :
    (toPointwiseCalculus L Fm C Y).InteriorModelOfIndependentValues := by
  intro S Z Ψ Cs hC hind
  obtain ⟨Z', hZ', hnear, heq⟩ := h5 (Y.A S) m S.card (codim_frame_of_codim_frame_empty Fm Y S hc) (hs S) Z.1 Ψ.1.1
    ((fun u : NormalizedTube (Y.A S) => u.1) '' Cs) Z.2 Ψ.2.1 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact hC hu)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hli⟩ := hind u hu
      exact ⟨fun l => (a l).1.1, fun l => ⟨(a l).2.1, ha l⟩, linearIndependent_log_of_logNorm a u hli⟩)
  exact ⟨⟨Z', hZ'⟩, fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (hnear u.1 ⟨u, hu, rfl⟩),
    fun w hw => heq w.1 w.2 hw⟩

theorem hasCharts_gluedPoints (n : ℕ) (h6 : HasChartsOfEffectiveDimLE k n) (hn : (Y.A ∅).effectiveDim ≤ n) (hA : (Y.A ∅).IsAdmissible) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m)
    (hs : (Y.A (CubeVariables.cubeVariables 0)).ResolvedForSmaller m 0) : (toPointwiseCalculus L Fm C Y).toGerm.HasChartsAtIrrationalPoints := by
  rintro w J ⟨φ, hφ⟩
  have hI : (Y.A (CubeVariables.cubeVariables 0)).HasIrrationalLevel w.1 := by
    refine ⟨powIdeal φ.num.1.1 φ.den.1.2, powIdeal φ.den.1.1 φ.num.1.2, isStable_powIdeal C φ.num.2.1 _, isStable_powIdeal C φ.den.2.1 _, ?_⟩
    have e : φ.log w = _ := logNorm_sub_eq L φ.num φ.den w
    rw [e] at hφ
    exact hφ.of_div_natCast _
  obtain ⟨I, hI, hcl⟩ := h6 (Y.A (CubeVariables.cubeVariables 0)) m (by rw [effectiveDim_frame_eq Fm]; exact hn) hA (codim_frame_of_codim_frame_empty Fm Y _ hc) hs
    w.1 w.2 hI J.1.1 J.2.1
  refine ⟨⟨I, hI⟩, fun w' hw' => mem_interior_of_near _ _ (fun z hz => hz) w' (hcl w'.1 ⟨w'.2, fun J' hJ' => ?_⟩)⟩
  have e : logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (CubeVariables.cubeVariables 0))) w' =
      logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (CubeVariables.cubeVariables 0))) w := hw' ⟨(J', 1), hJ', one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ'.1 hJ'.1 w'.2.1 w.2.1 e

theorem principalFamily_gluedPoints (h3 : PrincipalFamilyOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hl : ∀ S, (Y.A S).ResolvedInLowerCodim m) (i : ℕ) :
    (toPointwiseCalculus L Fm C Y).toGerm.ResolutionFamilyProperty i := by
  intro nn K₀ K ψ a' a I s₀ s _ _ ha hK₀ hK hle
  have hM : (0 : ℝ) < ((ψ.num.1.2 * ψ.den.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos ψ.num.2.2 ψ.den.2.2)
  have see2 : ∀ (t : StableIdeal (Y.A (CubeVariables.cubeVariables i))) (u : NormalizedTube (Y.A (CubeVariables.cubeVariables i))),
      u ∈ interior (dominatedLocus t ψ.num) ∩ interior (dominatedLocus t ψ.den) →
      IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F (fun z => (Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t.1 (powIdeal ψ.num.1.1 ψ.den.1.2) z ∧
        (Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t.1 (powIdeal ψ.den.1.1 ψ.num.1.2) z) u.1 := fun t u hu => by
    rw [← interior_inter] at hu
    exact near_of_mem_interior _ _ (fun z hz => ⟨(isDominatedAt_powIdeal_iff L C ψ.num.2.1 ψ.den.2.2).2 hz.1,
      (isDominatedAt_powIdeal_iff L C ψ.den.2.1 ψ.num.2.2).2 hz.2⟩) u hu
  obtain ⟨t₀, t, ht₀, ht⟩ := h3 (Y.A (CubeVariables.cubeVariables i)) m (codim_frame_of_codim_frame_empty Fm Y _ hc) (hl _) nn
    ((fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K₀) (fun l => (fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K l)
    (powIdeal ψ.num.1.1 ψ.den.1.2) (powIdeal ψ.den.1.1 ψ.num.1.2) I.1.1 s₀.1 (fun l => (s l).1)
    (a' * _) (a * _) (isStable_powIdeal C ψ.num.2.1 _) (isStable_powIdeal C ψ.den.2.1 _) I.2.1 s₀.2 (fun l => (s l).2)
    (mul_lt_mul_of_pos_right ha hM) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (fun l => by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact see2 s₀ u (hK₀ hu))
    (fun l => by rintro _ ⟨u, hu, rfl⟩; exact see2 (s l) u (hK l hu))
    (fun l => by
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨h1, h2⟩ := hle l ⟨hu, (log_sub_le_mul_iff_logNorm_sub_le L ψ.num ψ.den u a).1 hx⟩
      refine ⟨⟨u, h1, rfl⟩, ?_⟩
      have h2' : u ∈ interior (dominatedLocus (s l) (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal (s l))) := by
        rw [interior_inter]; exact h2
      exact near_of_mem_interior _ _ (fun z hz => hz) u h2')
  have pout : ∀ (s' t' : StableIdeal (Y.A (CubeVariables.cubeVariables i))) (K' : Set (NormalizedTube (Y.A (CubeVariables.cubeVariables i)))),
      (∀ w ∈ (fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K',
        IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t'.1 I.1.1) w ∧
        IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t'.1 s'.1) w ∧
        (IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt s'.1 I.1.1) w →
          IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt s'.1 t'.1) w)) →
      K' ⊆ interior (dominatedLocus t' I) ∧ K' ⊆ interior (dominatedLocus t' (toRationalIdeal s')) ∧
        K' ∩ interior (dominatedLocus s' I) ⊆ interior (dominatedLocus s' (toRationalIdeal t')) := fun s' t' K' h =>
    ⟨fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).1,
     fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).2.1,
     fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u ((h u.1 ⟨u, hu.1, rfl⟩).2.2
       (near_of_mem_interior _ _ (fun z hz => hz) u hu.2))⟩
  refine ⟨⟨t₀, ht₀.1⟩, fun l => ⟨t l, (ht l).1.1⟩, pout s₀ ⟨t₀, ht₀.1⟩ K₀ ht₀.2, fun l =>
    ⟨pout (s l) ⟨t l, (ht l).1.1⟩ (K l) (ht l).1.2, fun u hu => ?_⟩⟩
  have hnr := (ht l).2 u.1 ⟨u, hu.1, rfl⟩ ((log_sub_le_mul_iff_logNorm_sub_le L ψ.num ψ.den u a').2 hu.2)
  show u ∈ interior (dominatedLocus (⟨t l, (ht l).1.1⟩ : StableIdeal _) (toRationalIdeal ⟨t₀, ht₀.1⟩)) ∩
    interior (dominatedLocus (⟨t₀, ht₀.1⟩ : StableIdeal _) (toRationalIdeal ⟨t l, (ht l).1.1⟩))
  rw [← interior_inter]
  exact mem_interior_of_near _ _ (fun z hz => hz) u hnr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
