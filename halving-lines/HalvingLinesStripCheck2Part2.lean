module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk16 : stripCertificateChunkCheck30 2 stripCertificate2 4096 = true := by
  decide +kernel

theorem stripCertificate2_chunk17 : stripCertificateChunkCheck30 2 stripCertificate2 4352 = true := by
  decide +kernel

theorem stripCertificate2_chunk18 : stripCertificateChunkCheck30 2 stripCertificate2 4608 = true := by
  decide +kernel

theorem stripCertificate2_chunk19 : stripCertificateChunkCheck30 2 stripCertificate2 4864 = true := by
  decide +kernel

theorem stripCertificate2_chunk20 : stripCertificateChunkCheck30 2 stripCertificate2 5120 = true := by
  decide +kernel

theorem stripCertificate2_chunk21 : stripCertificateChunkCheck30 2 stripCertificate2 5376 = true := by
  decide +kernel

theorem stripCertificate2_chunk22 : stripCertificateChunkCheck30 2 stripCertificate2 5632 = true := by
  decide +kernel

theorem stripCertificate2_chunk23 : stripCertificateChunkCheck30 2 stripCertificate2 5888 = true := by
  decide +kernel

end HalvingLines
