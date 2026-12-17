import Mathlib

namespace LargeCharacteristic

namespace LatticeIndexDrop

variable {r : ℕ}

private def dot (ε : Fin r → ℕ) (l : Fin r → ℤ) : ℤ := ∑ i, (ε i : ℤ) * l i

private theorem dot_add (ε : Fin r → ℕ) (l l' : Fin r → ℤ) :
    dot ε (l + l') = dot ε l + dot ε l' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_smul (ε : Fin r → ℕ) (k : ℤ) (l : Fin r → ℤ) :
    dot ε (k • l) = k * dot ε l := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem dot_zero (ε : Fin r → ℕ) : dot ε 0 = 0 := by simp [dot]

private theorem init_add (v w : Fin (r + 1) → ℤ) :
    Fin.init v + Fin.init w = Fin.init (v + w) := rfl

private theorem init_smul (k : ℤ) (v : Fin (r + 1) → ℤ) :
    k • Fin.init v = Fin.init (k • v) := rfl

private theorem init_snoc_add (a b : Fin r → ℤ) (c d : ℤ) :
    Fin.init ((Fin.snoc a c : Fin (r + 1) → ℤ) + Fin.snoc b d) = a + b := by
  rw [← init_add, Fin.init_snoc, Fin.init_snoc]

private theorem last_snoc_add (a b : Fin r → ℤ) (c d : ℤ) :
    ((Fin.snoc a c : Fin (r + 1) → ℤ) + (Fin.snoc b d : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ)
      (Fin.last r) = c + d := by
  rw [Pi.add_apply, Fin.snoc_last, Fin.snoc_last]

private theorem ext_snoc {v w : Fin (r + 1) → ℤ} (h1 : Fin.init v = Fin.init w)
    (h2 : v (Fin.last r) = w (Fin.last r)) : v = w := by
  rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, h1, h2]

private theorem snoc_last (l : Fin r → ℤ) (c : ℤ) :
    (Fin.snoc l c : Fin (r + 1) → ℤ) (Fin.last r) = c := Fin.snoc_last (α := fun _ => ℤ) _ _

private theorem init_snoc (l : Fin r → ℤ) (c : ℤ) :
    Fin.init (Fin.snoc l c : Fin (r + 1) → ℤ) = l := Fin.init_snoc (α := fun _ => ℤ) _ _

private def phi (n : ℕ) (ε : Fin r → ℕ) : (Fin (r + 1) → ℤ) →+ (Fin (r + 1) → ℤ) :=
  AddMonoidHom.mk' (fun v => Fin.snoc (Fin.init v) ((n : ℤ) * v (Fin.last r) - dot ε (Fin.init v)))
    (fun v w => by
      apply ext_snoc
      · rw [init_snoc_add, init_snoc]; rfl
      · rw [last_snoc_add, snoc_last, Pi.add_apply, ← init_add, dot_add]
        ring)

private def psi (d₀ : Fin r → ℤ) (a₀ : ℕ) : (Fin (r + 1) → ℤ) →+ (Fin (r + 1) → ℤ) :=
  AddMonoidHom.mk'
    (fun v => Fin.snoc (Fin.init v + v (Fin.last r) • d₀) (-(a₀ : ℤ) * v (Fin.last r)))
    (fun v w => by
      apply ext_snoc
      · rw [init_snoc_add, init_snoc, ← init_add, Pi.add_apply, add_smul]
        abel
      · rw [last_snoc_add, snoc_last, Pi.add_apply]
        ring)

private def chiPhi (n : ℕ) (ε : Fin r → ℕ) : (Fin (r + 1) → ℤ) →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp
    (AddMonoidHom.mk' (fun w => w (Fin.last r) + dot ε (Fin.init w))
      (fun v w => by rw [Pi.add_apply, ← init_add, dot_add]; ring))

private def chiPsi (a₀ : ℕ) : (Fin (r + 1) → ℤ) →+ ZMod a₀ :=
  (Int.castAddHom (ZMod a₀)).comp
    (AddMonoidHom.mk' (fun w => w (Fin.last r)) (fun v w => by rw [Pi.add_apply]))

private def initHom : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) :=
  AddMonoidHom.mk' Fin.init (fun v w => (init_add v w).symm)

private theorem chiPhi_apply (n : ℕ) (ε : Fin r → ℕ) (w : Fin (r + 1) → ℤ) :
    chiPhi n ε w = ((w (Fin.last r) + dot ε (Fin.init w) : ℤ) : ZMod n) := rfl

private theorem chiPsi_apply (a₀ : ℕ) (w : Fin (r + 1) → ℤ) :
    chiPsi (r := r) a₀ w = ((w (Fin.last r) : ℤ) : ZMod a₀) := rfl

private theorem phi_apply (n : ℕ) (ε : Fin r → ℕ) (v : Fin (r + 1) → ℤ) :
    phi n ε v = Fin.snoc (Fin.init v) ((n : ℤ) * v (Fin.last r) - dot ε (Fin.init v)) := rfl

private theorem psi_apply (d₀ : Fin r → ℤ) (a₀ : ℕ) (v : Fin (r + 1) → ℤ) :
    psi d₀ a₀ v = Fin.snoc (Fin.init v + v (Fin.last r) • d₀) (-(a₀ : ℤ) * v (Fin.last r)) := rfl

private theorem range_phi (n : ℕ) (ε : Fin r → ℕ) : (phi n ε).range = (chiPhi n ε).ker := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, chiPhi_apply, phi_apply, snoc_last, init_snoc,
      sub_add_cancel, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · intro hw
    rw [AddMonoidHom.mem_ker, chiPhi_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
    obtain ⟨c, hc⟩ := hw
    refine ⟨Fin.snoc (Fin.init w) c, ?_⟩
    apply ext_snoc
    · rw [phi_apply, init_snoc, init_snoc]
    · rw [phi_apply, snoc_last, init_snoc, snoc_last]
      linarith

private theorem range_psi (d₀ : Fin r → ℤ) (a₀ : ℕ) : (psi d₀ a₀).range = (chiPsi a₀).ker := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, chiPsi_apply, psi_apply, snoc_last, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, ZMod.natCast_self, neg_zero, zero_mul]
  · intro hw
    rw [AddMonoidHom.mem_ker, chiPsi_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
    obtain ⟨c, hc⟩ := hw
    refine ⟨Fin.snoc (Fin.init w + c • d₀) (-c), ?_⟩
    apply ext_snoc
    · rw [psi_apply, init_snoc, init_snoc, snoc_last, neg_smul]
      abel
    · rw [psi_apply, snoc_last, snoc_last, hc]
      ring

private theorem index_ker_of_surjective {m : ℕ} [NeZero m] (χ : (Fin (r + 1) → ℤ) →+ ZMod m)
    (hχ : Function.Surjective χ) : χ.ker.index = m := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective χ hχ, AddSubgroup.card_top,
    Nat.card_zmod]

private theorem chiPhi_surjective (n : ℕ) (ε : Fin r → ℕ) : Function.Surjective (chiPhi n ε) := by
  intro x
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨Fin.snoc 0 c, ?_⟩
  rw [chiPhi_apply, snoc_last, init_snoc, dot_zero, add_zero]

private theorem chiPsi_surjective (a₀ : ℕ) : Function.Surjective (chiPsi (r := r) a₀) := by
  intro x
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨Fin.snoc 0 c, by rw [chiPsi_apply, snoc_last]⟩

private theorem psi_injective (d₀ : Fin r → ℤ) {a₀ : ℕ} (ha₀ : 1 ≤ a₀) :
    Function.Injective (psi d₀ a₀) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hlast := congrFun hv (Fin.last r)
  rw [psi_apply, snoc_last, Pi.zero_apply] at hlast
  have ha : (a₀ : ℤ) ≠ 0 := by exact_mod_cast (show a₀ ≠ 0 by omega)
  have hk : v (Fin.last r) = 0 := by
    rcases mul_eq_zero.1 hlast with h | h
    · exact absurd (neg_eq_zero.1 h) ha
    · exact h
  have hinit := congrArg Fin.init hv
  rw [psi_apply, init_snoc, hk, zero_smul, add_zero] at hinit
  exact ext_snoc hinit hk

private theorem initHom_surjective : Function.Surjective (initHom (r := r)) :=
  fun l => ⟨Fin.snoc l 0, init_snoc l 0⟩

theorem index_lt_of_mem (M : AddSubgroup (Fin r → ℤ)) (M' : AddSubgroup (Fin (r + 1) → ℤ))
    (n : ℕ) (hn : 1 ≤ n) (ε : Fin r → ℕ) (hε : ∀ l ∈ M, (n : ℤ) ∣ ∑ i, (ε i : ℤ) * l i)
    (hbase : ∀ l ∈ M, (Fin.snoc l ((∑ i, (ε i : ℤ) * l i) / n) : Fin (r + 1) → ℤ) ∈ M')
    (d₀ : Fin r → ℤ) (K₀ : ℤ) (a₀ : ℕ) (ha₀ : 1 ≤ a₀) (ha₀n : a₀ < n)
    (hK₀ : (n : ℤ) * K₀ - ∑ i, (ε i : ℤ) * d₀ i = -(a₀ : ℤ))
    (hw₀ : (Fin.snoc d₀ K₀ : Fin (r + 1) → ℤ) ∈ M') (hfin : M.index ≠ 0) :
    0 < M'.index ∧ M'.index < M.index := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero a₀ := ⟨by omega⟩
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hK₀' : dot ε d₀ = (n : ℤ) * K₀ + a₀ := by unfold dot; linarith
  have hPi : (M.comap initHom).index = M.index :=
    AddSubgroup.index_comap_of_surjective M initHom_surjective
  have hHi : ((M.comap initHom).map (psi d₀ a₀)).index = M.index * a₀ := by
    rw [AddSubgroup.index_map_of_injective _ (psi_injective d₀ ha₀), hPi, range_psi,
      index_ker_of_surjective _ (chiPsi_surjective a₀)]
  have hHle : (M.comap initHom).map (psi d₀ a₀) ≤ (phi n ε).range := by
    rintro _ ⟨v, hv, rfl⟩
    have hl : Fin.init v ∈ M := hv
    obtain ⟨q, hq⟩ := hε _ hl
    have hq' : dot ε (Fin.init v) = (n : ℤ) * q := hq
    rw [range_phi, AddMonoidHom.mem_ker, chiPhi_apply, psi_apply, snoc_last, init_snoc,
      ZMod.intCast_zmod_eq_zero_iff_dvd, dot_add, dot_smul, hK₀', hq']
    exact ⟨q + v (Fin.last r) * K₀, by ring⟩
  have hNi : (((M.comap initHom).map (psi d₀ a₀)).comap (phi n ε)).index * n = M.index * a₀ := by
    rw [AddSubgroup.index_comap, ← hHi, ← AddSubgroup.relIndex_mul_index hHle, range_phi,
      index_ker_of_surjective _ (chiPhi_surjective n ε)]
  have hNle : ((M.comap initHom).map (psi d₀ a₀)).comap (phi n ε) ≤ M' := by
    intro v hv
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_map] at hv
    obtain ⟨u, hu, huv⟩ := hv
    have hl : Fin.init u ∈ M := hu
    obtain ⟨q, hq⟩ := hε _ hl
    have hq' : dot ε (Fin.init u) = (n : ℤ) * q := hq
    have h1 := congrArg Fin.init huv
    rw [psi_apply, phi_apply, init_snoc, init_snoc] at h1
    have h2 := congrFun huv (Fin.last r)
    rw [psi_apply, phi_apply, snoc_last, snoc_last, ← h1, dot_add, dot_smul, hK₀', hq'] at h2
    have hsum : (∑ i, (ε i : ℤ) * Fin.init u i) / n = q := by
      rw [hq]; exact mul_div_cancel_left₀ q hn0
    have hb := hbase _ hl
    rw [hsum] at hb
    have hv : v = Fin.snoc (Fin.init u) q + u (Fin.last r) • (Fin.snoc d₀ K₀ : Fin (r + 1) → ℤ) := by
      apply ext_snoc
      · rw [← init_add, ← init_smul, init_snoc, init_snoc, h1]
      · rw [Pi.add_apply, Pi.smul_apply, snoc_last, snoc_last, smul_eq_mul]
        apply mul_left_cancel₀ hn0
        linarith
    rw [hv]
    exact add_mem hb (zsmul_mem hw₀ _)
  have hNpos : (((M.comap initHom).map (psi d₀ a₀)).comap (phi n ε)).index ≠ 0 := by
    intro h
    rw [h, zero_mul] at hNi
    exact mul_ne_zero hfin (by omega) hNi.symm
  have hdvd := AddSubgroup.index_dvd_of_le hNle
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hNpos) hdvd
  have hlt : (((M.comap initHom).map (psi d₀ a₀)).comap (phi n ε)).index * n < M.index * n := by
    rw [hNi]; exact Nat.mul_lt_mul_of_pos_left ha₀n (Nat.pos_of_ne_zero hfin)
  exact ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hNpos),
    lt_of_le_of_lt hle (Nat.lt_of_mul_lt_mul_right hlt)⟩

end LatticeIndexDrop

end LargeCharacteristic
