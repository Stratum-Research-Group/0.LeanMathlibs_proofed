import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.WeaklyRegularTuple
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.QuasiRegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.WeaklyRegularOfHeightEqLength
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.WeaklyRegularTuples
noncomputable section

section

universe u

open MvPolynomial IsLocalRing

variable {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.rename_mem_map_C {σ τ : Type*} (k : σ → τ) (J : Ideal S) {G : MvPolynomial σ S}
    (hG : G ∈ Ideal.map (C : S →+* MvPolynomial σ S) J) :
    rename k G ∈ Ideal.map (C : S →+* MvPolynomial τ S) J := by
  have h := Ideal.mem_map_of_mem (rename k : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom hG
  rw [Ideal.map_map] at h
  have e : (rename k : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom.comp
      (C : S →+* MvPolynomial σ S) = C := RingHom.ext fun a => by simp
  rwa [e] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_fin_zero (f : Fin 0 → S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular f := by
  intro n
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_map_C_of_homogeneous_eval_mem_pow_succ f n fun F _ hev => ?_
  have hF := eq_C_of_isEmpty F
  rw [hF, eval_C] at hev
  rw [hF, hev, map_zero]
  exact Ideal.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_succ {c : ℕ} (f : Fin (c + 1) → S) (f' : Fin c → S) (hf' : ∀ s, f s.castSucc = f' s)
    (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular f')
    (hx : ∀ a, a * f (Fin.last c) ∈ Ideal.span (Set.range f') →
      a ∈ Ideal.span (Set.range f')) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular f := by
  have hI'I : Ideal.span (Set.range f') ≤ Ideal.span (Set.range f) :=
    Ideal.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.castSucc, hf' s⟩)
  have hxI : f (Fin.last c) ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
  have hcomp : f ∘ Fin.castSucc = f' := funext hf'
  intro n
  induction n with
  | zero =>
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_map_C_of_homogeneous_eval_mem_pow_succ f 0 fun F hF hev => ?_
    have hF0 : F = C (coeff 0 F) := by
      rw [← homogeneousComponent_zero, homogeneousComponent_eq_self hF]
    rw [hF0, eval_C] at hev
    rw [hF0, hev, map_zero]
    exact Ideal.zero_mem _
  | succ n ih =>
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_map_C_of_homogeneous_eval_mem_pow_succ f (n + 1) fun F hF hev => ?_
    obtain ⟨G, H, hG, hH, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isSplitHomogeneous_of_isHomogeneous hF
    have hev' : eval f' G + f (Fin.last c) * eval f H = 0 := by
      have := hev
      simp only [eval_add, eval_rename, eval_mul, eval_X, hcomp] at this
      exact this
    have h1 : f (Fin.last c) * eval f H ∈ Ideal.span (Set.range f') ^ (n + 1) := by
      have e : f (Fin.last c) * eval f H = -eval f' G := by linear_combination hev'
      rw [e]
      exact neg_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.eval_mem_pow_of_isHomogeneous f' hG)
    have h2 : eval f H ∈ Ideal.span (Set.range f') ^ (n + 1) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.mem_pow_of_mul_mem_pow_of_isQuasiRegular f' hQ _ hx (n + 1) _ h1
    have hHI : H ∈ Ideal.map C (Ideal.span (Set.range f)) :=
      ih H hH (Ideal.pow_right_mono hI'I _ h2)
    obtain ⟨H', hH', hH'e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.exists_homogeneous_eval_eq_of_mem_pow f' (n + 1) h2
    have h3 : G + C (f (Fin.last c)) * H' ∈ Ideal.map C (Ideal.span (Set.range f')) :=
      hQ (n + 1) _ (hG.add (by simpa using (isHomogeneous_C _ (f (Fin.last c))).mul hH'))
        (by rw [eval_add, eval_mul, eval_C, hH'e, hev']; exact Ideal.zero_mem _)
    have hGI : G ∈ Ideal.map C (Ideal.span (Set.range f)) := by
      have e : G = (G + C (f (Fin.last c)) * H') - C (f (Fin.last c)) * H' := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.map_mono hI'I h3)
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hxI))
    exact Ideal.add_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.rename_mem_map_C _ _ hGI) (Ideal.mul_mem_left _ _ hHI)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_of_isWeaklyRegularTuple : ∀ (c : ℕ) (f : Fin c → S), _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple f → _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.IsQuasiRegular f := by
  intro c
  induction c with
  | zero => intro f _; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_fin_zero f
  | succ c ih =>
    intro f hf
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.isQuasiRegular_succ f (fun s => f s.castSucc) (fun _ => rfl) (ih _ hf.init) fun a ha => ?_
    have h := hf (Fin.last c) a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.image_lt_last_eq_range_castSucc] at h
    exact h ha

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.QuasiRegularSequence.WeaklyRegularTuples
