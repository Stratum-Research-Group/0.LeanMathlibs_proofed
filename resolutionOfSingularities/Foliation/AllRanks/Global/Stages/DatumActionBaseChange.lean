import Foliation.AllRanks.Global.Stages.AdjoinRootRestriction
namespace Foliation.AllRanks.Resolution.DerivationDatum end Foliation.AllRanks.Resolution.DerivationDatum

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

section gen
variable {A : Type*} [CommRing A]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.add_act (Δ : DerivationDatum A) (a b : Fin Δ.rank → A) (f : A) :
    Δ.action (a + b) f = Δ.action a f + Δ.action b f := by
  simp only [DerivationDatum.action, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.sub_act (Δ : DerivationDatum A) (a b : Fin Δ.rank → A) (f : A) :
    Δ.action (a - b) f = Δ.action a f - Δ.action b f := by
  simp only [DerivationDatum.action, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.smul_act (Δ : DerivationDatum A) (g : A) (a : Fin Δ.rank → A) (f : A) :
    Δ.action (g • a) f = g * Δ.action a f := by
  simp only [DerivationDatum.action, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.zero_act (Δ : DerivationDatum A) (f : A) : Δ.action 0 f = 0 := by
  simp [DerivationDatum.action]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.sum_act (Δ : DerivationDatum A) {ι : Type*} (s : Finset ι) (a : ι → Fin Δ.rank → A) (f : A) :
    Δ.action (∑ t ∈ s, a t) f = ∑ t ∈ s, Δ.action (a t) f := by
  simp only [DerivationDatum.action, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.act_single_one (Δ : DerivationDatum A) (i : Fin Δ.rank) (f : A) : Δ.action (Pi.single i 1) f = Δ.derivation i f := by
  simp [DerivationDatum.action, Pi.single_apply]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.mem_G_singleton_iff (Δ : DerivationDatum A) (x : A) (ξ : Fin Δ.rank → A) : ξ ∈ Δ.fieldsVanishingOn [x] ↔ Δ.action ξ x = 0 := by
  simp [DerivationDatum.fieldsVanishingOn]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.zero_mem_G_singleton (Δ : DerivationDatum A) (x : A) : (0 : Fin Δ.rank → A) ∈ Δ.fieldsVanishingOn [x] :=
  (DerivationDatum.mem_G_singleton_iff Δ x 0).2 (DerivationDatum.zero_act Δ x)

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.add_mem_G_singleton (Δ : DerivationDatum A) (x : A) (a b : Fin Δ.rank → A) (ha : a ∈ Δ.fieldsVanishingOn [x]) (hb : b ∈ Δ.fieldsVanishingOn [x]) :
    a + b ∈ Δ.fieldsVanishingOn [x] := by
  rw [DerivationDatum.mem_G_singleton_iff] at ha hb ⊢; rw [DerivationDatum.add_act, ha, hb, add_zero]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.smul_mem_G_singleton (Δ : DerivationDatum A) (x : A) (g : A) (a : Fin Δ.rank → A) (ha : a ∈ Δ.fieldsVanishingOn [x]) :
    g • a ∈ Δ.fieldsVanishingOn [x] := by
  rw [DerivationDatum.mem_G_singleton_iff] at ha ⊢; rw [DerivationDatum.smul_act, ha, mul_zero]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.sum_smul_mem_G_singleton (Δ : DerivationDatum A) (x : A) {ι : Type*} (s : Finset ι) (g : ι → A) (v : ι → Fin Δ.rank → A)
    (hv : ∀ t ∈ s, v t ∈ Δ.fieldsVanishingOn [x]) : (∑ t ∈ s, g t • v t) ∈ Δ.fieldsVanishingOn [x] := by
  rw [DerivationDatum.mem_G_singleton_iff, DerivationDatum.sum_act]
  exact Finset.sum_eq_zero fun t ht => by rw [DerivationDatum.smul_act, (DerivationDatum.mem_G_singleton_iff Δ x _).1 (hv t ht), mul_zero]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_mem_G_singleton (Δ : DerivationDatum A) (hD : Δ.IsLieDatum) (x : A) (a b : Fin Δ.rank → A) (ha : a ∈ Δ.fieldsVanishingOn [x])
    (hb : b ∈ Δ.fieldsVanishingOn [x]) : Δ.bracket a b ∈ Δ.fieldsVanishingOn [x] := by
  rw [DerivationDatum.mem_G_singleton_iff] at ha hb ⊢
  rw [hD.2.2 a b x, ha, hb, Foliation.AllRanks.Global.Stages.derivationDatum_action_zero, Foliation.AllRanks.Global.Stages.derivationDatum_action_zero, sub_self]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_add_left (Δ : DerivationDatum A) (a b z : Fin Δ.rank → A) :
    Δ.bracket (a + b) z = Δ.bracket a z + Δ.bracket b z := by
  funext k
  simp only [DerivationDatum.bracket, Pi.add_apply, DerivationDatum.add_act, Foliation.AllRanks.Global.Stages.derivationDatum_action_add, add_mul, Finset.sum_add_distrib]
  ring

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_add_right (Δ : DerivationDatum A) (a z w : Fin Δ.rank → A) :
    Δ.bracket a (z + w) = Δ.bracket a z + Δ.bracket a w := by
  funext k
  simp only [DerivationDatum.bracket, Pi.add_apply, DerivationDatum.add_act, Foliation.AllRanks.Global.Stages.derivationDatum_action_add, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_smul_left (Δ : DerivationDatum A) (f : A) (a z : Fin Δ.rank → A) :
    Δ.bracket (f • a) z = f • Δ.bracket a z - Δ.action z f • a := by
  funext k
  have h : ∑ i, ∑ j, (f • a) i * z j * Δ.structConst i j k = f * ∑ i, ∑ j, a i * z j * Δ.structConst i j k := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp only [DerivationDatum.bracket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h, DerivationDatum.smul_act, Foliation.AllRanks.Global.Stages.derivationDatum_action_mul]
  ring

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_smul_right (Δ : DerivationDatum A) (f : A) (a z : Fin Δ.rank → A) :
    Δ.bracket a (f • z) = f • Δ.bracket a z + Δ.action a f • z := by
  funext k
  have h : ∑ i, ∑ j, a i * (f • z) j * Δ.structConst i j k = f * ∑ i, ∑ j, a i * z j * Δ.structConst i j k := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [DerivationDatum.bracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h, DerivationDatum.smul_act, Foliation.AllRanks.Global.Stages.derivationDatum_action_mul]
  ring

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.zero_brk (Δ : DerivationDatum A) (z : Fin Δ.rank → A) : Δ.bracket 0 z = 0 := by
  have h := DerivationDatum.brk_smul_left Δ 0 0 z
  simpa [Foliation.AllRanks.Global.Stages.derivationDatum_action_zero] using h

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.brk_zero (Δ : DerivationDatum A) (a : Fin Δ.rank → A) : Δ.bracket a 0 = 0 := by
  have h := DerivationDatum.brk_smul_right Δ 0 a 0
  simpa [Foliation.AllRanks.Global.Stages.derivationDatum_action_zero] using h

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.eq_sum_smul_of_act_eq_zero (Δ : DerivationDatum A) (x : A) (Y : Fin Δ.rank → A) (ξ : Fin Δ.rank → A) (hξ : Δ.action ξ x = 0) :
    ξ = ∑ i, ξ i • (Pi.single i 1 - Δ.derivation i x • Y) := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, ξ i * (Pi.single i (1 : A) : Fin Δ.rank → A) k = ξ k := by
    simp [Pi.single_apply]
  have h2 : ∑ i, ξ i * (Δ.derivation i x * Y k) = 0 := by
    have e : ∑ i, ξ i * (Δ.derivation i x * Y k) = Δ.action ξ x * Y k := by
      simp only [DerivationDatum.action, Finset.sum_mul, mul_assoc]
    rw [e, hξ, zero_mul]
  rw [h1, h2, sub_zero]

variable {B : Type*} [CommRing B]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.baseChange_D (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) : (Δ.baseChange σ D').derivation = D' := rfl

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.baseChange_act (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) (hc : Δ.CompatibleDerivations σ D')
    (a : Fin Δ.rank → A) (f : A) :
    (Δ.baseChange σ D').action (fun i => σ (a i)) (σ f) = σ (Δ.action a f) := by
  simp only [DerivationDatum.action, DerivationDatum.baseChange_D, _root_.map_sum, _root_.map_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i f]

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.baseChange_brk (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) (hc : Δ.CompatibleDerivations σ D')
    (a b : Fin Δ.rank → A) :
    (Δ.baseChange σ D').bracket (fun i => σ (a i)) (fun i => σ (b i)) = fun k => σ (Δ.bracket a b k) := by
  funext k
  simp only [DerivationDatum.bracket]
  rw [DerivationDatum.baseChange_act Δ σ D' hc, DerivationDatum.baseChange_act Δ σ D' hc]
  simp only [_root_.map_sub, _root_.map_add, _root_.map_sum, _root_.map_mul]
  rfl

abbrev baseChangeDatum (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) : DerivationDatum B :=
  ⟨Δ.rank, D', fun i j k => σ (Δ.structConst i j k), Δ.ideal.map σ⟩

theorem baseChange_eq_baseChangeDatum (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) : Δ.baseChange σ D' = baseChangeDatum Δ σ D' := rfl

theorem baseChangeDatum_D (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) : (baseChangeDatum Δ σ D').derivation = D' := rfl

theorem baseChangeDatum_act (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) (hc : Δ.CompatibleDerivations σ D')
    (a : Fin Δ.rank → A) (f : A) :
    (baseChangeDatum Δ σ D').action (fun i => σ (a i)) (σ f) = σ (Δ.action a f) := DerivationDatum.baseChange_act Δ σ D' hc a f

theorem baseChangeDatum_brk (Δ : DerivationDatum A) (σ : A →+* B) (D' : Fin Δ.rank → IntDerivation B) (hc : Δ.CompatibleDerivations σ D')
    (a b : Fin Δ.rank → A) :
    (baseChangeDatum Δ σ D').bracket (fun i => σ (a i)) (fun i => σ (b i)) = fun k => σ (Δ.bracket a b k) :=
  DerivationDatum.baseChange_brk Δ σ D' hc a b

end gen

section m1
variable {A : Type*} [CommRing A]

theorem exists_eq_sum_pow_adjoinedRoot (n : ℕ) (F : A) (hn : 1 ≤ n) (m : RootAdjoinedRing n F) :
    ∃ c : ℕ → A, m = ∑ k ∈ Finset.range n, algebraMap A (RootAdjoinedRing n F) (c k) * adjoinedRoot n F ^ k := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h10 : (0 : RootAdjoinedRing n F) = 1 := by
      rw [← _root_.map_one (algebraMap A (RootAdjoinedRing n F)), ← _root_.map_zero (algebraMap A (RootAdjoinedRing n F)),
        Subsingleton.elim (0 : A) 1]
    have := subsingleton_of_zero_eq_one h10
    exact ⟨fun _ => 0, Subsingleton.elim _ _⟩
  · have hmon : (X ^ n - Polynomial.C F : A[X]).Monic := monic_X_pow_sub_C F (by omega)
    have hne : (X ^ n - Polynomial.C F : A[X]) ≠ 1 := by
      intro h
      have h' := natDegree_X_pow_sub_C (n := n) F
      rw [h, natDegree_one] at h'
      omega
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective m
    have hdeg : (p %ₘ (X ^ n - Polynomial.C F)).natDegree < n := by
      have h' := natDegree_modByMonic_lt p hmon hne
      rwa [natDegree_X_pow_sub_C] at h'
    refine ⟨fun k => (p %ₘ (X ^ n - Polynomial.C F)).coeff k, ?_⟩
    have e : p = p %ₘ (X ^ n - Polynomial.C F) +
        (X ^ n - Polynomial.C F) * (p /ₘ (X ^ n - Polynomial.C F)) :=
      (modByMonic_add_div p (X ^ n - Polynomial.C F)).symm
    have e2 : AdjoinRoot.mk (X ^ n - Polynomial.C F) p =
        AdjoinRoot.mk (X ^ n - Polynomial.C F) (p %ₘ (X ^ n - Polynomial.C F)) := by
      conv_lhs => rw [e]
      rw [_root_.map_add, _root_.map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [e2]
    conv_lhs => rw [as_sum_range' _ _ hdeg]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]

theorem coeff_eq_zero_of_sum_pow_adjoinedRoot_eq_zero (n : ℕ) (F : A) (hn : 1 ≤ n) (c : ℕ → A)
    (h : ∑ k ∈ Finset.range n, algebraMap A (RootAdjoinedRing n F) (c k) * adjoinedRoot n F ^ k = 0) :
    ∀ k < n, c k = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro k _; exact Subsingleton.elim _ _
  · have hmon : (X ^ n - Polynomial.C F : A[X]).Monic := monic_X_pow_sub_C F (by omega)
    obtain ⟨q, hq⟩ : ∃ q : A[X], q = ∑ k ∈ Finset.range n, Polynomial.C (c k) * X ^ k := ⟨_, rfl⟩
    have hmk : AdjoinRoot.mk (X ^ n - Polynomial.C F) q = 0 := by
      rw [hq, _root_.map_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
    have hcoeff : ∀ k, q.coeff k = if k < n then c k else 0 := by
      intro k
      rw [hq, finsetSum_coeff]
      simp [coeff_C_mul, coeff_X_pow]
    have hdeg : q.degree < (X ^ n - Polynomial.C F : A[X]).degree := by
      rw [degree_X_pow_sub_C (by omega), degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff, if_neg (by omega)]
    have hq0 : q = 0 := by
      have h1 := (modByMonic_eq_self_iff hmon).2 hdeg
      have h2 := (modByMonic_eq_zero_iff_dvd hmon).2 (AdjoinRoot.mk_eq_zero.1 hmk)
      rw [← h1, h2]
    intro k hk
    have h' := hcoeff k
    rw [hq0, coeff_zero, if_pos hk] at h'
    exact h'.symm

end m1

end Foliation.AllRanks.Global.Stages

end
