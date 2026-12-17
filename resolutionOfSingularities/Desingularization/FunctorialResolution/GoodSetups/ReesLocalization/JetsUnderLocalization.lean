import Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.LocalizedReesSubalgebras
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.JetsUnderLocalization
import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
namespace Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.JetsUnderLocalization
universe u

section

section

variable {k : Type u} [Field k] {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [CommRing B'] [CommRing KB']
  [Algebra B' KB'] [Algebra k B] [Algebra k B'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (φ : KB →+* KB') (hφ : φ.comp (algebraMap B KB) = (algebraMap B' KB').comp (algebraMap B B'))
  (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB') (q m : ℕ)
  (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q →ₐ[k] B ⧸ QB.baseIdeal ^ m) (κ'' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
  (io : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q)
  (hκ : ∀ c, κ'' (io c) = Ideal.Quotient.mk _ (algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ c))))
  (hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m)
  (hM : ∀ ν, ∀ x ∈ QB.piece ν, φ x ∈ QB'.piece ν)

include hφ hIm hM in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_pow_smul {ν : ℕ × ℕ} {x : KB} (hx : x ∈ QB.baseIdeal ^ m • QB.piece ν) :
    φ x ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  refine Submodule.smul_induction_on hx (fun a ha n hn => ?_) (fun x y hx hy => ?_)
  · rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (hIm (Ideal.mem_map_of_mem _ ha)) (hM ν n hn)
  · rw [map_add]; exact Submodule.add_mem _ hx hy

include hφ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_smul {ιx : Type*} [Fintype ιx] (x : KB) (a : ιx → B) (v : ιx → KB) :
    φ (x - ∑ i, a i • v i) = φ x - ∑ i, algebraMap B B' (a i) • φ (v i) := by
  rw [map_sub, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, Algebra.smul_def]

include hκ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.lift_sub_lift_mem_pow (c : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) :
    algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ c)) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io c)) ∈ QB'.baseIdeal ^ m := by
  rw [← Ideal.Quotient.eq, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift, hκ]

include hκ hIm in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.quotient_map_eq_mk (f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s) :
    κ'' (io f) = Ideal.Quotient.mk _ (algebraMap B B' s) := by
  rw [hκ, Ideal.Quotient.eq]
  apply hIm
  rw [← map_sub]
  exact Ideal.mem_map_of_mem _ (by rw [← Ideal.Quotient.eq, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift, hfs])

include hφ hκ hIm hM in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_mem_of_swap {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} {x : KB} (c : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q)
    (v : ιx → KB) (hv : ∀ i, v i ∈ QB.piece ν)
    (h : x - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) :
    φ x - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io (c i))) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_pow_smul φ hφ QB QB' m hIm hM h
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_smul φ hφ] at h1
  have h2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν) (fun i => algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i))))
    (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io (c i)))) (fun i => φ (v i)) (fun i => _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.lift_sub_lift_mem_pow QB QB' q m κ κ'' io hκ (c i))
    (fun i => hM ν _ (hv i))
  have := Submodule.add_mem _ h1 h2
  convert this using 1
  abel

include hφ hκ hIm hM in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.sub_sum_mem_of_localized_rep {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} (f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) {x' : KB'} {x : KB} (n : ℕ)
    (hn : algebraMap B' (KB') (algebraMap B B' s) ^ n * x' = φ x)
    (c : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (v : ιx → KB) (hv : ∀ i, v i ∈ QB.piece ν)
    (h : x - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) :
    x' - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (↑(hfu.unit⁻¹) ^ n * io (c i))) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  set u := IsLocalization.Away.invSelf (S := B') s with hu_def
  have hu : algebraMap B B' s * u = 1 := IsLocalization.Away.mul_invSelf s
  have hx' : x' = u ^ n • φ x := by
    rw [← hn, Algebra.smul_def, ← mul_assoc, map_pow, ← mul_pow, ← map_mul, mul_comm u, hu, map_one,
      one_pow, one_mul]
  have hfk := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.quotient_map_eq_mk s QB QB' q m κ κ'' io hκ hIm f hfs
  have hU : κ'' ↑(hfu.unit⁻¹) = Ideal.Quotient.mk _ u := by
    have e1 : κ'' ↑(hfu.unit⁻¹) * κ'' (io f) = 1 := by
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
    have e2 : Ideal.Quotient.mk (QB'.baseIdeal ^ m) u * Ideal.Quotient.mk _ (algebraMap B B' s) = 1 := by
      rw [← map_mul, mul_comm, hu, map_one]
    rw [hfk] at e1
    calc κ'' ↑(hfu.unit⁻¹) = κ'' ↑(hfu.unit⁻¹) *
          (Ideal.Quotient.mk (QB'.baseIdeal ^ m) u * Ideal.Quotient.mk _ (algebraMap B B' s)) := by rw [e2, mul_one]
      _ = Ideal.Quotient.mk (QB'.baseIdeal ^ m) u *
          (κ'' ↑(hfu.unit⁻¹) * Ideal.Quotient.mk _ (algebraMap B B' s)) := by ring
      _ = Ideal.Quotient.mk (QB'.baseIdeal ^ m) u := by rw [e1, mul_one]
  have h1 := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_pow_smul φ hφ QB QB' m hIm hM h
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_smul φ hφ] at h1
  have h1' := Submodule.smul_mem _ (u ^ n) h1
  have h2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν)
    (fun i => u ^ n * algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i))))
    (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (↑(hfu.unit⁻¹) ^ n * io (c i)))) (fun i => φ (v i)) ?_ (fun i => hM ν _ (hv i))
  · have := Submodule.add_mem _ h1' h2
    convert this using 1
    rw [hx', smul_sub, Finset.smul_sum]
    simp only [smul_smul]
    abel
  · intro i
    rw [← Ideal.Quotient.eq, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift]
    simp only [map_mul, map_pow, hU, hκ]

include hφ hκ hIm hM in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.coeffs_eq_of_localized_rep {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} (f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) (hsurj : ∀ c' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q, ∃ (d : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (n : ℕ), c' * io f ^ n = io d)
    (hinj : ∀ x ∈ QB.piece ν, φ x ∈ QB'.baseIdeal ^ m • QB'.piece ν → ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν)
    (v : ιx → KB) (hv : ∀ i, v i ∈ QB.piece ν)
    (huniq0 : ∀ c : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q, (∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) → c = 0)
    {x' : KB'} (c₁ c₂ : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q)
    (h₁ : x' - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (c₁ i)) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν)
    (h₂ : x' - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (c₂ i)) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν) : c₁ = c₂ := by
  classical
  set d : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q := fun i => c₁ i - c₂ i with hd_def
  have hY : ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (d i)) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
    have a1 := Submodule.sub_mem _ h₂ h₁
    have a2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν) (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (d i)))
      (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (c₁ i)) - _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (c₂ i))) (fun i => φ (v i))
      (by intro i; rw [← Ideal.Quotient.eq]; simp only [hd_def, map_sub, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift]) (fun i => hM ν _ (hv i))
    have := Submodule.add_mem _ a2 a1
    convert this using 1
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  choose e N hN using fun i => hsurj (d i)
  set N0 := ∑ i, N i with hN0
  have hle : ∀ i, N i ≤ N0 := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)
  set e' : ιx → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q := fun i => e i * f ^ (N0 - N i) with he'_def
  have he' : ∀ i, d i * io f ^ N0 = io (e' i) := by
    intro i
    simp only [he'_def, map_mul, map_pow]
    rw [← hN i, mul_assoc, ← pow_add, Nat.add_sub_cancel' (hle i)]
  have hfk := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.quotient_map_eq_mk s QB QB' q m κ κ'' io hκ hIm f hfs
  have hZ : ∑ i, algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i))) • φ (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
    have b1 := Submodule.smul_mem _ (algebraMap B B' s ^ N0) hY
    rw [Finset.smul_sum] at b1
    simp only [smul_smul] at b1
    have b2 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν) (fun i => algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i))))
      (fun i => algebraMap B B' s ^ N0 * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (d i))) (fun i => φ (v i)) ?_ (fun i => hM ν _ (hv i))
    · have := Submodule.add_mem _ b2 b1
      convert this using 1
      abel
    · intro i
      rw [← Ideal.Quotient.eq, ← hκ, ← he' i, map_mul κ'', map_pow κ'', hfk, map_mul (Ideal.Quotient.mk (QB'.baseIdeal ^ m)),
        map_pow (Ideal.Quotient.mk (QB'.baseIdeal ^ m)), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift, mul_comm]
  have hy : (∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i)) • v i) ∈ QB.piece ν :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  have hphi : φ (∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i)) • v i) =
      ∑ i, algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i))) • φ (v i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, Algebra.smul_def]
  obtain ⟨k0, hk⟩ := hinj _ hy (by rw [hphi]; exact hZ)
  have hz : ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (f ^ k0 * e' i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν := by
    have c1 := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.sum_smul_sub_sum_smul_mem (QB.baseIdeal ^ m) (QB.piece ν) (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (f ^ k0 * e' i)))
      (fun i => s ^ k0 * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (e' i))) v ?_ hv
    · rw [Finset.smul_sum] at hk
      simp only [smul_smul] at hk
      have := Submodule.add_mem _ c1 hk
      convert this using 1
      abel
    · intro i
      rw [← Ideal.Quotient.eq]
      simp only [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift, hfs]
  have h0 := huniq0 _ hz
  funext i
  have hi : f ^ k0 * e' i = 0 := congrFun h0 i
  have hio : io (e' i) = 0 := by
    have := congrArg io hi
    rw [map_mul, map_pow, map_zero] at this
    exact ((hfu.pow k0).mul_right_eq_zero).1 this
  have hd : d i * io f ^ N0 = 0 := by rw [he' i, hio]
  have hd' : d i = 0 := ((hfu.pow N0).mul_left_eq_zero).1 hd
  exact sub_eq_zero.1 hd'

end

section

variable {k : Type u} [Field k] {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [CommRing B'] [CommRing KB']
  [Algebra B' KB'] [Algebra k B] [Algebra k B'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (φ : KB →+* KB') (hφ : φ.comp (algebraMap B KB) = (algebraMap B' KB').comp (algebraMap B B'))
  (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB') (q m : ℕ)
  (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q →ₐ[k] B ⧸ QB.baseIdeal ^ m) (κ'' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
  (io : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q)
  (hκ : ∀ c, κ'' (io c) = Ideal.Quotient.mk _ (algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ c))))
  (hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m)
  (hM : ∀ ν, ∀ x ∈ QB.piece ν, φ x ∈ QB'.piece ν)

include hφ hκ hIm hM in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.isJetOf_localization (f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) (hsurj : ∀ c' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q, ∃ (d : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q) (n : ℕ), c' * io f ^ n = io d)
    (hspan : ∀ ν, ∀ x' ∈ QB'.piece ν, ∃ n : ℕ, ∃ x ∈ QB.piece ν,
      algebraMap B' (KB') (algebraMap B B' s) ^ n * x' = φ x)
    (hinj : ∀ ν, ∀ x ∈ QB.piece ν, φ x ∈ QB'.baseIdeal ^ m • QB'.piece ν → ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν)
    (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q)) (w : Fin J.rank → KB) (hJ : QB.IsJetBasis q m κ J w) :
    QB'.IsJetBasis q m κ'' (J.map io.toRingHom) (fun i => φ (w i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJ
  have hv : ∀ (ν : ℕ × ℕ) (i : {i // J.degree i = ν}), w i.1 ∈ QB.piece ν := fun ν ⟨i, hi⟩ => hi ▸ h1 i
  refine ⟨fun i => hM _ _ (h1 i), ?_, ?_, ?_, ?_⟩
  · intro ν hν x' hx'
    show ∃! c : {i // J.degree i = ν} → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal q,
      x' - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (c i)) • φ (w i.1) ∈ QB'.baseIdeal ^ m • QB'.piece ν
    obtain ⟨n, x, hx, hn⟩ := hspan ν x' hx'
    obtain ⟨c, hc, -⟩ := h2 ν hν x hx
    have huniq0 : ∀ c : {i // J.degree i = ν} → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal q,
        (∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i)) • w i.1 ∈ QB.baseIdeal ^ m • QB.piece ν) → c = 0 := by
      intro c hc
      obtain ⟨c0, -, hu⟩ := h2 ν hν 0 (Submodule.zero_mem _)
      have e1 := hu c (by show (0 : KB) - _ ∈ _; rw [zero_sub]; exact Submodule.neg_mem _ hc)
      have e2 := hu 0 (by
        show (0 : KB) - _ ∈ _
        rw [zero_sub]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ (hv ν i))
        rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift]; exact map_zero κ)
      rw [e1, e2]
    have hex := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.sub_sum_mem_of_localized_rep s φ hφ QB QB' q m κ κ'' io hκ hIm hM (ιx := {i // J.degree i = ν}) (ν := ν) (x' := x') (x := x) f hfs hfu n hn c (fun i => w i.1) (hv ν) hc
    exact ⟨_, hex, fun c' hc' => _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.coeffs_eq_of_localized_rep s φ hφ QB QB' q m κ κ'' io hκ hIm hM (ιx := {i // J.degree i = ν}) (ν := ν) (x' := x') f hfs hfu hsurj (hinj ν)
      (fun i => w i.1) (hv ν) huniq0 c' _ hc' hex⟩
  · intro i j hij
    show φ (w i) * φ (w j) - ∑ l : {l // J.degree l = J.degree i + J.degree j},
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io (J.mulCoeff i j l.1))) • φ (w l.1) ∈ QB'.baseIdeal ^ m • QB'.piece (J.degree i + J.degree j)
    have := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_mem_of_swap φ hφ QB QB' q m κ κ'' io hκ hIm hM (ιx := {l // J.degree l = J.degree i + J.degree j}) (ν := J.degree i + J.degree j) (x := w i * w j) (fun l => J.mulCoeff i j l.1) (fun l => w l.1) (hv _) (h3 i j hij)
    rw [map_mul] at this
    exact this
  · show (1 : KB') - ∑ l : {l // J.degree l = 0}, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io (J.unitCoeff l.1))) • φ (w l.1) ∈
      QB'.baseIdeal ^ m • QB'.piece 0
    have := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_mem_of_swap φ hφ QB QB' q m κ κ'' io hκ hIm hM (ιx := {l // J.degree l = 0}) (ν := 0) (x := 1) (fun l => J.unitCoeff l.1) (fun l => w l.1) (hv _) h4
    rw [map_one] at this
    exact this
  · intro i n n' hi
    show φ (w i) - ∑ l : {l // J.degree l = (n + 1, n')}, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ'' (io (J.levelMap i l.1))) • φ (w l.1) ∈
      QB'.baseIdeal ^ m • QB'.piece (n + 1, n')
    exact _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_sub_sum_mem_of_swap φ hφ QB QB' q m κ κ'' io hκ hIm hM (ιx := {l // J.degree l = (n + 1, n')}) (ν := (n + 1, n')) (x := w i) (fun l => J.levelMap i l.1) (fun l => w l.1) (hv _) (h5 i n n' hi)

end

end

end Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.JetsUnderLocalization
