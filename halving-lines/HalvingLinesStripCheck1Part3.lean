module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk24 : stripCertificateChunkCheck30 1 stripCertificate1 6144 = true := by
  decide +kernel

theorem stripCertificate1_chunk25 : stripCertificateChunkCheck30 1 stripCertificate1 6400 = true := by
  decide +kernel

theorem stripCertificate1_chunk26 : stripCertificateChunkCheck30 1 stripCertificate1 6656 = true := by
  decide +kernel

theorem stripCertificate1_chunk27 : stripCertificateChunkCheck30 1 stripCertificate1 6912 = true := by
  decide +kernel

theorem stripCertificate1_chunk28 : stripCertificateChunkCheck30 1 stripCertificate1 7168 = true := by
  decide +kernel

theorem stripCertificate1_chunk29 : stripCertificateChunkCheck30 1 stripCertificate1 7424 = true := by
  decide +kernel

theorem stripCertificate1_chunk30 : stripCertificateChunkCheck30 1 stripCertificate1 7680 = true := by
  decide +kernel

theorem stripCertificate1_chunk31 : stripCertificateChunkCheck30 1 stripCertificate1 7936 = true := by
  decide +kernel

end HalvingLines
