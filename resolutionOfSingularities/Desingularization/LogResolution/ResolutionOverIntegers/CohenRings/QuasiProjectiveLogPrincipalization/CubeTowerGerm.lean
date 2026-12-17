import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.CubePatching.UniformizationGerms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Set
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ} {t : Fin m → k}
variable {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

noncomputable instance instTopologicalSpaceCubeNormSphere (i : ℕ) : TopologicalSpace (CubeNormSphere T i) := CubeNormSphere.topology T i

theorem FieldwiseExtensionality.ext_of_fields_eq {i : ℕ} {a b : StableRationalIdeal V t B T i} (hJ : a.J = b.J) (hD : a.D = b.D) : a = b := by
  cases a; cases b; cases hJ; cases hD; rfl

noncomputable abbrev idealNorm {i : ℕ} (J : IdealSheaf k (T.Kf i)) (w : CubeNormSphere T i) : ℝ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X J w.1

variable (h : BaseGermAxioms V t B T)
include h

theorem stable_coord : ∀ i (l : Fin i), IsStableOnCube V t B T i (coordIdeal T i l)
  | 0, l => l.elim0
  | i+1, l => by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [coordIdeal, Fin.lastCases_last]; exact h.stab_mu i
    · simp only [coordIdeal, Fin.lastCases_castSucc]; exact h.stab_pull i _ (stable_coord i l)

theorem D_pos {i : ℕ} (a : StableRationalIdeal V t B T i) : (0 : ℝ) < a.D := by exact_mod_cast a.hD

def ratIdealOne (i : ℕ) : StableRationalIdeal V t B T i := ⟨unitIdeal, 1, h.stab_one i, le_rfl⟩
def ratIdealBoundary (i : ℕ) : StableRationalIdeal V t B T i := ⟨(T.X' i).F.π, 1, h.stab_pi i, le_rfl⟩
def ratIdealGenerator (i : ℕ) : StableRationalIdeal V t B T (i+1) := ⟨cubeVariableIdeal T i, 1, h.stab_mu i, le_rfl⟩
def ratIdealCoordinate (i : ℕ) (l : Fin i) : StableRationalIdeal V t B T i := ⟨coordIdeal T i l, 1, stable_coord h i l, le_rfl⟩
def ratIdealMul {i : ℕ} (a b : StableRationalIdeal V t B T i) : StableRationalIdeal V t B T i :=
  ⟨idealMul (idealPow a.J b.D) (idealPow b.J a.D), a.D * b.D,
    h.stab_mul _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ), Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 a.hD) (Nat.one_le_iff_ne_zero.1 b.hD))⟩
def ratIdealSup {i : ℕ} (a b : StableRationalIdeal V t B T i) : StableRationalIdeal V t B T i :=
  ⟨idealAdd (idealPow a.J b.D) (idealPow b.J a.D), a.D * b.D,
    h.stab_add _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ), Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 a.hD) (Nat.one_le_iff_ne_zero.1 b.hD))⟩
def ratIdealPow {i : ℕ} (a : StableRationalIdeal V t B T i) (q : {q : ℚ // 0 < q}) : StableRationalIdeal V t B T i :=
  ⟨idealPow a.J q.1.num.toNat, a.D * q.1.den, h.stab_pow _ _ _ a.hJ, Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 a.hD) q.1.den_nz)⟩
def ratIdealPull {i : ℕ} (a : StableRationalIdeal V t B T i) : StableRationalIdeal V t B T (i+1) :=
  ⟨pullToExtension (T.X' i).F.X a.J, a.D, h.stab_pull _ _ a.hJ, a.hD⟩

theorem log_mul {i : ℕ} (a b : StableRationalIdeal V t B T i) (w : CubeNormSphere T i) :
    logNorm (ratIdealMul h a b) w = logNorm a w + logNorm b w := by
  have ha := (h.norm_pos i _ a.hJ w).1
  have hb := (h.norm_pos i _ b.hJ w).1
  have hda := D_pos h a
  have hdb := D_pos h b
  simp only [logNorm, ratIdealMul]
  rw [h.norm_mul _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ), h.norm_pow _ _ _ a.hJ,
    h.norm_pow _ _ _ b.hJ, Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne', Real.log_pow,
    Real.log_pow]
  push_cast
  field_simp

theorem log_sup {i : ℕ} (a b : StableRationalIdeal V t B T i) (w : CubeNormSphere T i) :
    logNorm (ratIdealSup h a b) w = max (logNorm a w) (logNorm b w) := by
  have ha := (h.norm_pos i _ a.hJ w).1
  have hb := (h.norm_pos i _ b.hJ w).1
  have hda := D_pos h a
  have hdb := D_pos h b
  simp only [logNorm, ratIdealSup]
  rw [h.norm_add _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ), h.norm_pow _ _ _ a.hJ,
    h.norm_pow _ _ _ b.hJ]
  push_cast
  rcases le_total (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X a.J w.1 ^ b.D) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm (T.X' i).F.X b.J w.1 ^ a.D) with h1 | h1
  · have h2 := Real.log_le_log (pow_pos ha _) h1
    rw [Real.log_pow, Real.log_pow] at h2
    rw [max_eq_right h1, max_eq_right, Real.log_pow]
    · field_simp
    · rw [div_le_div_iff₀ hda hdb]; linarith
  · have h2 := Real.log_le_log (pow_pos hb _) h1
    rw [Real.log_pow, Real.log_pow] at h2
    rw [max_eq_left h1, max_eq_left, Real.log_pow]
    · field_simp
    · rw [div_le_div_iff₀ hdb hda]; linarith

theorem log_pow {i : ℕ} (a : StableRationalIdeal V t B T i) (q : {q : ℚ // 0 < q}) (w : CubeNormSphere T i) :
    logNorm (ratIdealPow h a q) w = (q.1 : ℝ) * logNorm a w := by
  have hda := D_pos h a
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  have hden : (0 : ℝ) < q.1.den := by exact_mod_cast q.1.den_pos
  simp only [logNorm, ratIdealPow]
  rw [h.norm_pow _ _ _ a.hJ, Real.log_pow]
  have e : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  rw [e, Rat.cast_def]
  push_cast
  field_simp

def normSphereRestrict (i : ℕ) (w : CubeNormSphere T (i+1)) : CubeNormSphere T i := ⟨_, h.res_L i w⟩

theorem continuous_projection (i : ℕ) : Continuous (normSphereRestrict h i) := continuous_induced_rng.2 (h.res_cont i)

omit h in
def seenMonomiallyLocus {i : ℕ} (s : CubeStableModel V t B T i) (J : StableRationalIdeal V t B T i) : Set (CubeNormSphere T i) :=
  {w | LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J.J w.1}

theorem ps_mul_eq_inter {i : ℕ} (s : CubeStableModel V t B T i) (a b : StableRationalIdeal V t B T i) :
    seenMonomiallyLocus s (ratIdealMul h a b) = seenMonomiallyLocus s a ∩ seenMonomiallyLocus s b := by
  ext w
  simp only [seenMonomiallyLocus, ratIdealMul, mem_ofPred_eq, mem_inter_iff]
  rw [h.ps_mul _ _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ),
    h.ps_pow _ _ _ _ a.hJ (by have := b.hD; omega),
    h.ps_pow _ _ _ _ b.hJ (by have := a.hD; omega)]

theorem inter_subset_ps_sup {i : ℕ} (s : CubeStableModel V t B T i) (a b : StableRationalIdeal V t B T i) :
    seenMonomiallyLocus s a ∩ seenMonomiallyLocus s b ⊆ seenMonomiallyLocus s (ratIdealSup h a b) := by
  rintro w ⟨ha, hb⟩
  simp only [seenMonomiallyLocus, ratIdealSup, mem_ofPred_eq] at ha hb ⊢
  exact h.ps_sup _ _ _ _ (h.stab_pow _ _ _ a.hJ) (h.stab_pow _ _ _ b.hJ) _
    ((h.ps_pow _ _ _ _ a.hJ (by have := b.hD; omega) _).2 ha)
    ((h.ps_pow _ _ _ _ b.hJ (by have := a.hD; omega) _).2 hb)

theorem ps_pow_eq {i : ℕ} (s : CubeStableModel V t B T i) (a : StableRationalIdeal V t B T i) (q : {q : ℚ // 0 < q}) :
    seenMonomiallyLocus s (ratIdealPow h a q) = seenMonomiallyLocus s a := by
  ext w
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  simp only [seenMonomiallyLocus, ratIdealPow, mem_ofPred_eq]
  exact h.ps_pow _ _ _ _ a.hJ (by omega) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Set
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ} {t : Fin m → k}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

noncomputable def cubeTowerGerm (h : BaseGermAxioms V t B T) : Desingularization.Patching.UniformizationData.{u} where
  L i := CubeNormSphere T i
  top i := CubeNormSphere.topology T i
  cpt i := h.cpt i
  t2 i := h.t2 i
  pr i := normSphereRestrict h i
  pr_cont i := continuous_projection h i
  LogFunctionIndex i := StableRationalIdeal V t B T i
  lg := logNorm
  lg_cont := h.lg_cont _
  lg_nonpos {i} J w := div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (h.norm_pos i _ J.hJ w).1.le
    (h.norm_pos i _ J.hJ w).2, Nat.cast_nonneg _⟩)
  one i := ratIdealOne h i
  pi i := ratIdealBoundary h i
  mul := ratIdealMul h
  sup := ratIdealSup h
  pow := ratIdealPow h
  mu i := ratIdealGenerator h i
  pull := ratIdealPull h
  lg_one i w := by simp [logNorm, ratIdealOne, h.norm_one i w]
  lg_pi i w := by simp [logNorm, ratIdealBoundary, w.2.2, Real.log_exp]
  lg_mul := log_mul h
  lg_sup := log_sup h
  lg_pow := log_pow h
  lg_pull {i} a w := by simp only [logNorm, ratIdealPull]; rw [h.norm_pull i _ a.hJ w]; rfl
  Str i := CubeStableModel V t B T i
  str_ne i := ⟨⟨unitIdeal, h.stab_one i⟩⟩
  idl s := ⟨s.1, 1, s.2, le_rfl⟩
  See s J := interior (seenMonomiallyLocus s J)
  see_open _ _ := isOpen_interior
  see_sub {i} s J := interior_mono fun w hw => h.ps_sub i s J.J J.hJ w hw
  see_idl {i} s := interior_mono fun w hw => h.ps_idl i s w hw
  see_pi {i} s := interior_mono fun w hw => h.ps_pi i s w hw
  see_mu {i} s := interior_mono fun w hw => by
    have := h.ps_crd (i+1) s (Fin.last i) w hw
    simp only [coordIdeal, Fin.lastCases_last] at this
    exact this
  crd i l := ratIdealCoordinate h i l
  crd_last i := FieldwiseExtensionality.ext_of_fields_eq (by simp [ratIdealCoordinate, ratIdealGenerator, coordIdeal]) rfl
  crd_cast i l := FieldwiseExtensionality.ext_of_fields_eq (by simp [ratIdealCoordinate, ratIdealPull, coordIdeal]) rfl
  see_crd {i} s l := interior_mono fun w hw => h.ps_crd i s l w hw
  see_trans {i} t' s J := by
    rw [← interior_inter]
    exact interior_mono fun w hw => h.ps_trans i s t' J.J J.hJ w hw.1 hw.2
  see_mul s a b := by rw [ps_mul_eq_inter h, interior_inter]
  see_sup s a b := by rw [← interior_inter]; exact interior_mono (inter_subset_ps_sup h s a b)
  see_pow s a q := by rw [ps_pow_eq h]
  see_loc {i} s a b J J' x y w ha hb hx hy hJJ hJ := by
    have hc : Continuous fun w' => logNorm a w' - logNorm b w' := (h.lg_cont i a).sub (h.lg_cont i b)
    have ho : IsOpen ((interior (seenMonomiallyLocus s a) ∩ interior (seenMonomiallyLocus s b) ∩ interior (seenMonomiallyLocus s J)) ∩
        (fun w' => logNorm a w' - logNorm b w') ⁻¹' Ioo x y) :=
      ((isOpen_interior.inter isOpen_interior).inter isOpen_interior).inter (isOpen_Ioo.preimage hc)
    refine mem_interior.2 ⟨_, ?_, ho, ⟨⟨⟨ha, hb⟩, hJ⟩, hx, hy⟩⟩
    rintro u ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    have g1 : u ∈ seenMonomiallyLocus s a := interior_subset h1
    have g2 : u ∈ seenMonomiallyLocus s b := interior_subset h2
    have g3 : u ∈ seenMonomiallyLocus s J := interior_subset h3
    exact h.ps_loc i s a b J J' u g1 g2
      (fun w' e => hJJ w' (by rw [e]; exact h4) (by rw [e]; exact h5)) g3
  up {i} s := ⟨pullToExtension (T.X' i).F.X s.1, h.stab_pull i _ s.2⟩
  idl_up s := FieldwiseExtensionality.ext_of_fields_eq rfl rfl
  see_up {i} s J := (preimage_interior_subset_interior_preimage (continuous_projection h i)).trans
    (interior_mono fun w hw => h.ps_up i s J.J J.hJ w hw)
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := True

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem resTo_restrict (w' : LocalSeminorm k K') : w'.RestrictsTo (LogPrincipalization.restrictToSubfield (K := K) w') := ⟨rfl, fun _ => rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm
