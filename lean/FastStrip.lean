import FastMobius

namespace Rectangles.Fast
open ArithmeticFunction

structure Residue where
  left : ℕ
  sign : ℤ
  deriving Repr, Inhabited, DecidableEq

def seed (d : ℕ) : Residue := ⟨d,1⟩

def strip (p : ℕ) (s : Residue) : Residue :=
  if p ∣ s.left then
    let l := s.left / p
    if p ∣ l then ⟨1,0⟩ else ⟨l,-s.sign⟩
  else s

def finish (s : Residue) : ℤ := if 1 < s.left then -s.sign else s.sign

/-- All candidates in [2,r] are absent, including composite candidates. -/
structure Clean (d r : ℕ) (s : Residue) : Prop where
  pos : 0 < s.left
  divides : s.left ∣ d
  weight : moebius d = s.sign * moebius s.left
  free : ∀ u, 2 ≤ u → u ≤ r → ¬u ∣ s.left

variable {p r d : ℕ} {s : Residue}

theorem start_clean (hd : 0 < d) : Clean d 1 (seed d) := by
  refine ⟨hd,dvd_refl d,by simp [seed],?_⟩
  intro u hu hu'
  omega

theorem Clean.skipped (h : Clean d r s) (hp : p = r+1) (hn : ¬p ∣ s.left) :
    Clean d p s := by
  refine ⟨h.pos,h.divides,h.weight,?_⟩
  intro u hu hu'
  rcases eq_or_lt_of_le hu' with he|he
  · exact he.symm ▸ hn
  · exact h.free u hu (by omega)

theorem Clean.next (h : Clean d r s) (hp : p = r+1) (hp2 : 2 ≤ p) :
    Clean d p (strip p s) := by
  by_cases hdv : p ∣ s.left
  case neg =>
    rw [strip,ite_eq_right hdv]
    exact h.skipped hp hdv
  have hp0 : 0 < p := by omega
  have hprime : Nat.Prime p := by
    refine Nat.prime_def_lt'.mpr ⟨hp2,?_⟩
    intro u hu hu' hud
    exact h.free u hu (by omega) (hud.trans hdv)
  let t := s.left / p
  have hmul : p*t = s.left := Nat.mul_div_cancel' hdv
  have htd : t ∣ s.left := by rw [← hmul]; exact dvd_mul_left _ _
  have hn := h.weight
  rw [← hmul] at hn
  rw [strip,ite_eq_left hdv]
  by_cases ht : p ∣ t
  · have hs : ¬Squarefree (p*t) := by
      intro hsq
      exact Nat.squarefree_iff_prime_squarefree.mp hsq p hprime (Nat.mul_dvd_mul_left p ht)
    rw [moebius_eq_zero_of_not_squarefree hs,mul_zero] at hn
    rw [show (if p ∣ s.left/p then (⟨1,0⟩:Residue) else ⟨s.left/p,-s.sign⟩) = ⟨1,0⟩
      from ite_eq_left ht]
    refine ⟨by decide,one_dvd d,by simp [hn],?_⟩
    intro u hu _ hu1
    have := Nat.le_of_dvd (show 0 < 1 by decide) hu1
    omega
  · have hco := hprime.coprime_iff_not_dvd.mpr ht
    rw [isMultiplicative_moebius.map_mul_of_coprime hco,moebius_apply_prime hprime] at hn
    rw [show (if p ∣ s.left/p then (⟨1,0⟩:Residue) else ⟨s.left/p,-s.sign⟩) = ⟨t,-s.sign⟩
      from ite_eq_right ht]
    refine ⟨Nat.pos_of_dvd_of_pos htd h.pos,htd.trans h.divides,?_,?_⟩
    · change moebius d = -s.sign * moebius t
      rw [hn]
      ring
    · intro u hu hu' hud
      rcases eq_or_lt_of_le hu' with he|he
      · subst u; exact ht hud
      · exact h.free u hu (by omega) (hud.trans htd)

theorem Clean.skip (h : Clean d r s) (hp : p = r+1) (hn : ¬p ∣ d) :
    Clean d p s := h.skipped hp fun u => hn (u.trans h.divides)

theorem Clean.done (h : Clean d r s) (hd : 0 < d) (hr : d.sqrt ≤ r) :
    finish s = moebius d := by
  rw [finish,h.weight]
  split
  · next ht =>
    have hprime : Nat.Prime s.left := by
      refine Nat.prime_def_le_sqrt.mpr ⟨ht,?_⟩
      intro u hu hu'
      exact h.free u hu ((hu'.trans (Nat.sqrt_le_sqrt (Nat.le_of_dvd hd h.divides))).trans hr)
    rw [moebius_apply_prime hprime]
    ring
  · next ht =>
    have he : s.left = 1 := by have := h.pos; omega
    rw [he,moebius_apply_one,mul_one]

#print axioms Clean.next
#print axioms Clean.done
end Rectangles.Fast
