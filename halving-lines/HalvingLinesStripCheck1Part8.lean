module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk64 : stripCertificateChunkCheck30 1 stripCertificate1 16384 = true := by
  decide +kernel

theorem stripCertificate1_chunk65 : stripCertificateChunkCheck30 1 stripCertificate1 16640 = true := by
  decide +kernel

theorem stripCertificate1_chunk66 : stripCertificateChunkCheck30 1 stripCertificate1 16896 = true := by
  decide +kernel

theorem stripCertificate1_chunk67 : stripCertificateChunkCheck30 1 stripCertificate1 17152 = true := by
  decide +kernel

theorem stripCertificate1_chunk68 : stripCertificateChunkCheck30 1 stripCertificate1 17408 = true := by
  decide +kernel

theorem stripCertificate1_chunk69 : stripCertificateChunkCheck30 1 stripCertificate1 17664 = true := by
  decide +kernel

theorem stripCertificate1_chunk70 : stripCertificateChunkCheck30 1 stripCertificate1 17920 = true := by
  decide +kernel

theorem stripCertificate1_chunk71 : stripCertificateChunkCheck30 1 stripCertificate1 18176 = true := by
  decide +kernel

end HalvingLines
