import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialSaturation
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {r m : ℕ}

def appendZero (r m : ℕ) : (Fin r → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun x := Fin.append x 0
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

def zeroAppend (r m : ℕ) : (Fin m → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun z := Fin.append 0 z
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

def prodNonnegExponents (m : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) : AddSubmonoid (Fin (r + m) → ℤ) where
  carrier := {q | (fun i => q (Fin.castAdd m i)) ∈ Q ∧ ∀ b, 0 ≤ q (Fin.natAdd r b)}
  zero_mem' := ⟨Q.zero_mem, fun _ => le_rfl⟩
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    exact ⟨Q.add_mem hp1 hq1, fun b => add_nonneg (hp2 b) (hq2 b)⟩

def toricGenerators (r : ℕ) {m : ℕ} (a : Fin r → ℤ) (N : Fin m → ℕ) : AddSubmonoid (Fin (r + m) → ℤ) :=
  AddSubmonoid.closure (Set.range fun b => appendZero r m (N b • a) - zeroAppend r m (Pi.single b 1))

def cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) : AddSubmonoid (Fin (r + m) → ℤ) :=
  saturation (prodNonnegExponents m Q ⊔ toricGenerators r a N)

@[simp] theorem appendZero_castAdd (x : Fin r → ℤ) (j : Fin r) : appendZero r m x (Fin.castAdd m j) = x j := by
  simp [appendZero]
@[simp] theorem appendZero_natAdd (x : Fin r → ℤ) (b : Fin m) : appendZero r m x (Fin.natAdd r b) = 0 := by
  simp [appendZero]
@[simp] theorem zeroAppend_castAdd (z : Fin m → ℤ) (j : Fin r) : zeroAppend r m z (Fin.castAdd m j) = 0 := by
  simp [zeroAppend]
@[simp] theorem zeroAppend_natAdd (z : Fin m → ℤ) (b : Fin m) : zeroAppend r m z (Fin.natAdd r b) = z b := by
  simp [zeroAppend]

theorem eq_appendZero_add_zeroAppend (q : Fin (r + m) → ℤ) :
    q = appendZero r m (fun j => q (Fin.castAdd m j)) + zeroAppend r m (fun b => q (Fin.natAdd r b)) := by
  funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

theorem single_natCast_eq_nsmul_single_one (b : Fin m) (t : ℕ) : (Pi.single b (t : ℤ) : Fin m → ℤ) = t • Pi.single b 1 := by
  funext c; simp only [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp

theorem zeroAppend_mem_closure {S : Set (Fin (r + m) → ℤ)} (hS : ∀ b, zeroAppend r m (Pi.single b 1) ∈ S) (z : Fin m → ℤ)
    (hz : ∀ b, 0 ≤ z b) : zeroAppend r m z ∈ AddSubmonoid.closure S := by
  have hz' : z = ∑ b, Pi.single b (((z b).toNat : ℕ) : ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    congr 1; funext b; rw [Int.toNat_of_nonneg (hz b)]
  rw [hz', map_sum]
  exact sum_mem fun b _ => by
    rw [single_natCast_eq_nsmul_single_one, map_nsmul]; exact nsmul_mem (AddSubmonoid.subset_closure (hS b)) _

theorem prodNonnegExponents_fg {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) : (prodNonnegExponents m Q).FG := by
  classical
  obtain ⟨S, hS, -⟩ := hQ.exists_minimal_closure_eq
  let G := S.image (appendZero r m) ∪ Finset.univ.image (fun b => zeroAppend r m (Pi.single b 1))
  refine (AddSubmonoid.fg_iff _).2 ⟨↑G, le_antisymm ?_ ?_, G.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, fun b => by simp⟩
      simp only [appendZero_castAdd]; exact hS ▸ AddSubmonoid.subset_closure hs
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, fun c => ?_⟩
      · simp only [zeroAppend_castAdd]; exact Q.zero_mem
      · simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp
  · intro q ⟨hq1, hq2⟩
    rw [eq_appendZero_add_zeroAppend q]
    refine add_mem ?_ (zeroAppend_mem_closure (fun b => Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩))) _ hq2)
    have h1 : (fun j => q (Fin.castAdd m j)) ∈ (AddSubmonoid.closure (S : Set (Fin r → ℤ))) := hS ▸ hq1
    have h2 : appendZero r m (fun j => q (Fin.castAdd m j)) ∈ (AddSubmonoid.closure (S : Set (Fin r → ℤ))).map (appendZero r m) :=
      AddSubmonoid.mem_map_of_mem _ h1
    rw [AddMonoidHom.map_mclosure] at h2
    refine AddSubmonoid.closure_mono ?_ h2
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, hs, rfl⟩))

theorem mem_prodNonnegExponents_of_nsmul_mem {Q : AddSubmonoid (Fin r → ℤ)} (hQ : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ prodNonnegExponents m Q → a ∈ prodNonnegExponents m Q := by
  rintro q n hn ⟨h1, h2⟩
  refine ⟨hQ _ n hn (by exact h1), fun b => ?_⟩
  have := h2 b
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  by_contra hc
  push_neg at hc
  have : (n : ℤ) * q (Fin.natAdd r b) < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  linarith

theorem closure_prodNonnegExponents_eq_top {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) :
    AddSubgroup.closure (prodNonnegExponents m Q : Set (Fin (r + m) → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  rw [eq_appendZero_add_zeroAppend q]
  refine add_mem ?_ ?_
  · have h1 : (fun j => q (Fin.castAdd m j)) ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hQ ▸ trivial
    have h2 := AddSubgroup.mem_map_of_mem (appendZero r m) h1
    rw [AddMonoidHom.map_closure] at h2
    refine AddSubgroup.closure_mono ?_ h2
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨by simpa using hs, fun b => by simp⟩
  · rw [← Finset.univ_sum_single (fun b => q (Fin.natAdd r b)), map_sum]
    refine sum_mem fun b _ => ?_
    have : (Pi.single b (q (Fin.natAdd r b)) : Fin m → ℤ) = q (Fin.natAdd r b) • Pi.single b 1 := by
      funext c; simp only [Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp
    rw [this, map_zsmul]
    refine zsmul_mem (AddSubgroup.subset_closure (show zeroAppend r m (Pi.single b 1) ∈ prodNonnegExponents m Q from
      ⟨by simp only [zeroAppend_castAdd]; exact Q.zero_mem, fun c => ?_⟩)) _
    simp only [zeroAppend_natAdd, Pi.single_apply]; split_ifs <;> simp

theorem exists_nsmul_append_one_sub_mem_prodNonnegExponents {Q : AddSubmonoid (Fin r → ℤ)} {a₀ : Fin r → ℤ} (ha₀ : a₀ ∈ Q)
    (hord : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) :
    Fin.append a₀ 1 ∈ prodNonnegExponents m Q ∧ ∀ a ∈ prodNonnegExponents m Q, ∃ n : ℕ, n • Fin.append a₀ 1 - a ∈ prodNonnegExponents m Q := by
  refine ⟨⟨by simpa using ha₀, fun b => by simp⟩, ?_⟩
  rintro q ⟨h1, h2⟩
  obtain ⟨n₁, hn₁⟩ := hord _ h1
  set t : ℕ := ∑ b, (q (Fin.natAdd r b)).toNat
  refine ⟨n₁ + t, ?_, fun b => ?_⟩
  · have : (fun j => ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.castAdd m j)) =
        (n₁ • a₀ - fun j => q (Fin.castAdd m j)) + t • a₀ := by
      funext j
      rw [Pi.sub_apply, Pi.smul_apply, Fin.append_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, add_smul]; abel
    show (fun j => ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.castAdd m j)) ∈ Q
    rw [this]; exact Q.add_mem hn₁ (Q.nsmul_mem ha₀ t)
  · show 0 ≤ ((n₁ + t) • Fin.append a₀ (1 : Fin m → ℤ) - q) (Fin.natAdd r b)
    rw [Pi.sub_apply, Pi.smul_apply, Fin.append_right, Pi.one_apply, nsmul_eq_mul, mul_one]
    have h3 : q (Fin.natAdd r b) ≤ ((q (Fin.natAdd r b)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (q (Fin.natAdd r b)).toNat ≤ t :=
      Finset.single_le_sum (f := fun c => (q (Fin.natAdd r c)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have h5 : ((q (Fin.natAdd r b)).toNat : ℤ) ≤ (t : ℤ) := by exact_mod_cast h4
    push_cast; linarith

theorem cubeChartMonoid_fg {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (a : Fin r → ℤ) (N : Fin m → ℕ) : (cubeChartMonoid Q a N).FG :=
  saturation_fg _ ((prodNonnegExponents_fg hQ).sup ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩))

theorem prodNonnegExponents_le_cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) : prodNonnegExponents m Q ≤ cubeChartMonoid Q a N :=
  le_sup_left.trans (le_saturation _)

theorem appendZero_nsmul_sub_zeroAppend_single_mem_cubeChartMonoid (Q : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (N : Fin m → ℕ) (b : Fin m) :
    appendZero r m (N b • a) - zeroAppend r m (Pi.single b 1) ∈ cubeChartMonoid Q a N :=
  le_saturation _ (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨b, rfl⟩))
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def appendUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0) :
    Fin (r + m) → K'ˣ :=
  Fin.append (fun j => Units.map (i : K →* K') (e j)) (fun b => Units.mk0 (v b) (hv b))

theorem laurentMonomial_appendUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0)
    (q : Fin (r + m) → ℤ) :
    laurentMonomial (appendUnits i e v hv) q = i (laurentMonomial e (fun j => q (Fin.castAdd m j))) * ∏ b, v b ^ q (Fin.natAdd r b) := by
  unfold laurentMonomial appendUnits
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, map_prod, map_zpow₀, Units.val_mul]

theorem laurentMonomial_appendUnits_of_mem_prodNonnegExponents (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    {Q : AddSubmonoid (Fin r → ℤ)} {q : Fin (r + m) → ℤ} (hq : q ∈ prodNonnegExponents m Q) :
    laurentMonomial (appendUnits i e v hv0) q = i (laurentMonomial e (fun j => q (Fin.castAdd m j))) * ∏ b, v b ^ (q (Fin.natAdd r b)).toNat := by
  rw [laurentMonomial_appendUnits]; congr 1
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hq.2 b)]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
